#!/usr/bin/env python3
"""Finite hitting/weak-DSIC search, exact witness verifier and RUP replay."""
import argparse
import gzip
import json
from collections import defaultdict
from fractions import Fraction
from pathlib import Path
from time import monotonic

HERE = Path(__file__).resolve().parent
CERT_DIR = HERE / "below_half_certs"
MODES = ("cyclic", "anonymous-cyclic", "dihedral", "anonymous-dihedral",
         "anonymous", "ordered")


def spec(text, mode):
    widths, cap = text.split(":")
    if "," in widths:
        w = tuple(map(int, widths.split(",")))
    else:
        w = (1,) * int(widths)
    cap = int(cap)
    if not (len(w) >= 2 and min(w) > 0 and 0 < cap < sum(w)):
        raise ValueError("positive weights and an intermediate cap required")
    if mode in MODES[:4] and len(set(w)) != 1:
        raise ValueError("cyclic symmetry requires equal widths")
    return w, cap


def scores(w):
    v = [0] * (1 << len(w))
    for s in range(1, len(v)):
        bit = s & -s
        v[s] = v[s ^ bit] + w[bit.bit_length() - 1]
    return v


def symmetry_cnf(w, cap):
    # A sound projected CNF: only the full/full cell is needed for UNSAT.
    k = len(w)
    # Variables 1,...,k are the inclusion bits of that cell.
    yield tuple(range(1, k+1))  # hitting
    yield tuple(range(-1, -k-1, -1))  # budget implies not all
    for j in range(1, k+1):
        nxt = j % k + 1
        yield (-j, nxt)
        yield (-nxt, j)


def cnf(w, cap, mode, anchor=True):
    """Clause iterator. Send the final variable count via StopIteration."""
    if mode in MODES[:4]:
        yield from symmetry_cnf(w, cap)
        return len(w)
    v = scores(w)
    N = len(v)
    anonymous = mode == "anonymous"
    masks = [s for s in range(N) if v[s] <= cap]
    last = 0
    cells = {}
    # All outputs for a profile are explicit; sequential at-most-one.
    for a in range(N):
        for b in range(a if anonymous else 0, N):
            cs = {}
            for s in masks:
                if (a and not a & s) or (b and not b & s):
                    continue
                last += 1
                cs[s] = last
            cells[a, b] = cs
            yield tuple(cs.values())
            # One full/full representative per orbit under weight-preserving
            # renaming. When ordered, this uses no agent-swap restriction.
            if anchor and a == b == N-1:
                groups = defaultdict(list)
                for j, weight in enumerate(w):
                    groups[weight].append(j)
                for s, x in cs.items():
                    if any(any(s & (1 << j) and not s & (1 << i)
                               for i, j in zip(js, js[1:]))
                           for js in groups.values()):
                        yield (-x,)
            prev = 0
            for x in tuple(cs.values())[:-1]:
                last += 1
                yield (-x, last)
                if prev:
                    yield (-prev, last)
                    yield (-prev, -x)
                prev = last
            if prev:
                yield (-tuple(cs.values())[-1], -prev)

    # Use a downward-closed availability menu at each fixed opponent.
    # Skip empty/singleton projections: a score with only one approved
    # selected bit can still matter for unequal weights, so keep singletons
    # in that case.
    minbits = 2 if len(set(w)) == 1 else 1
    proj = [s for s in masks if s.bit_count() >= minbits]
    subprojections = {}
    for s in proj:
        subprojections[s] = []
        if s.bit_count() > minbits:
            bits = s
            while bits:
                bit = bits & -bits
                bits ^= bit
                subprojections[s].append(s ^ bit)
    # For each a, only minimal projection sets can trigger an available score.
    thresholds = {}
    for a in range(1, N):
        t = a
        d_to_t = defaultdict(list)
        while t:
            if t in subprojections:
                low = min(w[j] for j in range(len(w)) if t & (1 << j))
                for d in range(v[t] - low + 1, v[t]+1):
                    d_to_t[d].append(t)
            t = (t-1) & a
        thresholds[a] = d_to_t
    for agent in range(1 if anonymous else 2):
        for fixed in range(N):
            menu = {s: last+i for i, s in enumerate(proj, 1)}
            last += len(menu)
            for s, q in menu.items():
                for t in subprojections[s]:
                    yield (-q, menu[t])
            for a in range(N):
                p = (a, fixed) if agent == 0 else (fixed, a)
                if anonymous and p[0] > p[1]:
                    p = p[::-1]
                cs = cells[p]
                for s, x in cs.items():
                    if s in menu:
                        yield (-x, menu[s])
                if not a or not cs:
                    continue
                pay = [(v[s & a], x) for s, x in cs.items()]
                floor = min(u for u, _ in pay)
                for d, ts in thresholds[a].items():
                    if d <= floor:
                        continue
                    last += 1
                    for t in ts:
                        yield (-menu[t], last)
                    for u, x in pay:
                        if u < d:
                            yield (-x, -last)
    return last


def verify_witness(data):
    """Verify every ordered true/opponent/deviation triple, independently of CNF."""
    w, cap = tuple(data["weights"]), data["cap"]
    mode, table = data["mode"], data["table"]
    need(mode in ("anonymous", "ordered"), "unexpected witness symmetry")
    need(all(type(x) is int and x > 0 for x in w) and
         type(cap) is int and 0 < cap < sum(w), "invalid budget")
    v = scores(w)
    N = len(v)
    need(len(table) == N*N and all(type(s) is int and 0 <= s < N
                                   for s in table), "invalid outcome masks")
    normalized = Fraction(1)
    min_raw = None
    tight = None
    hits = 0
    used = set()
    for a in range(N):
        for b in range(N):
            s = table[a*N+b]
            need(v[s] <= cap, ("budget", a, b, s))
            used.add(s)
            if mode == "anonymous":
                need(s == table[b*N+a], ("anonymity", a, b))
            for agent, t in enumerate((a, b)):
                if t:
                    need(v[s & t] > 0, ("hitting", a, b, t))
                    hits += 1
                    ratio = Fraction(v[s & t], v[t])
                    if tight is None or ratio < normalized:
                        normalized, tight = ratio, (a, b, s, agent)
            if a and b:
                raw = min(v[s & a], v[s & b])
                min_raw = raw if min_raw is None else min(raw, min_raw)
    for agent in (0, 1):
        for b in range(N):
            row = table[b::N] if agent == 0 else table[b*N:(b+1)*N]
            for a in range(N):
                true = v[row[a] & a]
                for d, s in enumerate(row):
                    if true < v[s & a]:
                        raise ValueError(("DSIC", agent, a, b, d, row[a], s))
    # The divisible raw benchmark on full-fiber profiles is an upper bound
    # on the discrete benchmark. Check its exact worst ratio independently.
    raw_benchmark = Fraction(1)
    for a in range(1, N):
        for b in range(1, N):
            shared = min(cap, v[a & b])
            opt = shared + min(Fraction(cap-shared, 2), v[a & ~b], v[b & ~a])
            s = table[a*N+b]
            raw_benchmark = min(raw_benchmark, Fraction(min(v[s & a], v[s & b]))/opt)
    # Concrete two-slab realization where E* equals focal demand.
    a, b, s, agent = tight
    focal = (a,b)[agent]
    partner = (b,a)[agent]
    p = table[1] if agent == 0 else table[N]
    h = min(Fraction(1,4), Fraction(cap, 4*v[focal]), Fraction(w[0], 4*v[focal]))
    # All quantities below are in units of 1/sum(w).
    focal_size = h*v[focal]
    pad_size = (1-h)*w[0]
    need(2*focal_size <= cap and pad_size >= focal_size, "invalid padding")
    focal_payoff = h*v[focal & s]
    partner_payoff = h*v[partner & s] + (1-h)*v[p & 1]
    raw_tight = min(focal_payoff, partner_payoff)/focal_size
    need(raw_tight == normalized, "raw tightness")
    return {"inequalities": 2*N**3, "hits": hits, "normalized": str(normalized),
            "max_cost": max(v[s] for s in used),
            "distinct_max_cost_outcomes": sum(v[s] == cap for s in used),
            "min_raw_full_fiber": str(Fraction(min_raw, sum(w))),
            "raw_approx_full_fiber": str(raw_benchmark),
            "raw_approx_continuum": str(raw_tight),
            "tight_masks_a_b_outcome_agent": tight,
            "tight_relative_slab": str(h)}


def need(test, detail):
    if not test:
        raise ValueError(detail)


def solution(w, cap, mode, positive):
    # Profile outcome and sequential auxiliary IDs are reconstructed in the
    # same deterministic order; no use of menu variables to decode a model.
    v = scores(w)
    N = len(v)
    table = [None]*(N*N)
    last = 0
    for a in range(N):
        for b in range(a if mode == "anonymous" else 0, N):
            opts = [s for s in range(N) if v[s] <= cap
                    and (not a or s & a) and (not b or s & b)]
            choices = [s for x, s in enumerate(opts, last+1) if x in positive]
            need(len(choices) == 1, ("decode", a, b))
            table[a*N+b] = choices[0]
            if mode == "anonymous":
                table[b*N+a] = choices[0]
            last += len(opts) + max(0, len(opts)-1)
    return {"weights": w, "cap": cap, "mode": mode, "table": table}


def write_json(path, data):
    with path.open("x") as out:
        json.dump(data, out, separators=(",", ":"), sort_keys=True)
        out.write("\n")


def solve(args):
    from pysat.solvers import Solver
    w, cap = spec(args.case, args.mode)
    start = monotonic()
    count = 0
    with Solver(name=args.backend, with_proof=args.proof is not None) as sat:
        for clause in cnf(w, cap, args.mode, not args.no_anchor):
            sat.add_clause(clause)
            count += 1
        print(f"CNF vars={sat.nof_vars()} clauses={count}", flush=True)
        if args.conflicts:
            sat.conf_budget(args.conflicts)
            result = sat.solve_limited()
        else:
            result = sat.solve()
        print(json.dumps({"status": {True: "SAT", False: "UNSAT", None: "UNKNOWN"}[result],
                          "seconds": round(monotonic()-start, 3),
                          "stats": sat.accum_stats()}), flush=True)
        if result:
            data = solution(w, cap, args.mode, {x for x in sat.get_model() if x > 0})
            check = verify_witness(data)
            print(json.dumps(check), flush=True)
            if args.witness:
                write_json(Path(args.witness), data)
        elif result is False and args.proof:
            lines = sat.get_proof()
            outpath = Path(args.proof)
            out = gzip.open(outpath, "xt") if outpath.suffix == ".gz" else outpath.open("x")
            with out:
                for line in lines or ():
                    out.write(line.rstrip() + "\n")
            print(f"proof={outpath.resolve()}", flush=True)


def rup(clauses, lines):
    """Plain textual RUP replay; deletes one matching clause per d line."""
    db = defaultdict(int)
    for c in clauses:
        db[tuple(sorted(c))] += 1
    steps = 0
    for ln in lines:
        ln = ln.split()
        if not ln or ln[0] == "c":
            continue
        delete = ln[0] == "d"
        lits = tuple(map(int, ln[delete:]))
        need(lits and lits[-1] == 0 and 0 not in lits[:-1], "RUP syntax")
        c = tuple(sorted(lits[:-1]))
        if delete:
            if db.get(c):
                db[c] -= 1
                if not db[c]:
                    del db[c]
            continue
        active = set(-x for x in c)
        clash = any(-x in active for x in active)
        while not clash:
            change = False
            for rule in db:
                if any(x in active for x in rule):
                    continue
                free = set(x for x in rule if -x not in active)
                if not free:
                    clash = True
                    break
                if len(free) == 1:
                    active.update(free)
                    change = True
            if not change:
                break
        need(clash, ("not RUP", steps+1, c))
        db[c] += 1
        steps += 1
        if not c:
            return steps
    raise ValueError("missing empty-clause conclusion")


def hinted_rup(clauses, lines):
    """Check the positive-hint fragment of LRAT, with deletions omitted."""
    proof = []
    original_ids = set()
    learned_ids = set()
    for line in lines:
        ns = list(map(int, line.split()))
        need(len(ns) >= 4 and ns[-1] == 0, "hinted RUP syntax")
        zero = ns.index(0)
        cid, c, hints = ns[0], ns[1:zero], ns[zero+1:-1]
        need(zero > 0 and hints and (not proof or cid > proof[-1][0])
             and all(0 < h < cid for h in hints), "bad RUP IDs or RAT hint")
        original_ids.update(h for h in hints if h not in learned_ids)
        proof.append((cid, c, hints))
        learned_ids.add(cid)
    need(proof and not proof[-1][1], "missing empty-clause conclusion")
    db = {}
    n = 0
    for n, clause in enumerate(clauses, 1):
        if n in original_ids:
            db[n] = clause
    need(len(db) == len(original_ids) and proof[0][0] > n, "bad base clause ID")
    for cid, c, hints in proof:
        active = set(-x for x in c)
        need(not any(-x in active for x in active), (cid, "tautological lemma"))
        for j, ref in enumerate(hints):
            rule = db[ref]
            need(not any(x in active for x in rule), (cid, ref, "satisfied hint"))
            remaining = set(x for x in rule if -x not in active)
            if j+1 == len(hints):
                need(not remaining, (cid, ref, "final hint not conflicting"))
            else:
                need(len(remaining) == 1, (cid, ref, "non-unit hint"))
                active.update(remaining)
        db[cid] = c
    return len(proof), len(original_ids)


def check_proof(case, mode, path, anchor=True):
    w, cap = spec(case, mode)
    path = Path(path)
    f = gzip.open(path, "rt") if path.suffix == ".gz" else path.open()
    with f:
        formula = cnf(w, cap, mode, anchor)
        if path.name.endswith(".lrat.gz") or path.suffix == ".lrat":
            additions, core = hinted_rup(formula, f)
            print(f"RUP {case} {mode}: {additions} hinted additions, {core} input clauses")
        else:
            print(f"RUP {case} {mode}: {rup(formula, f)} additions verified")


def export_dimacs(case, mode, path, anchor=True):
    w, cap = spec(case, mode)
    with Path(path).open("x") as out:
        out.write(" "*79 + "\n")
        n = 0
        nv = 0
        for clause in cnf(w, cap, mode, anchor):
            nv = max(nv, max(map(abs, clause), default=0))
            n += 1
            out.write(" ".join(map(str, clause)) + " 0\n")
        out.seek(0)
        out.write(f"p cnf {nv} {n}".ljust(79) + "\n")
    print(f"CNF vars={nv} clauses={n} path={Path(path).resolve()}")

def verify_all():
    manifest = json.loads((CERT_DIR / "certificates.json").read_text())
    need(bool(manifest), "empty proof manifest")
    for item in manifest:
        check_proof(item["case"], item["mode"], CERT_DIR / item["file"],
                    item.get("anchor", True))
    mandatory = HERE / "witness-7-3-anonymous.json"
    data = json.loads(mandatory.read_text())
    need(data["weights"] == [1]*7 and data["cap"] == 3 and
         data["mode"] == "anonymous", "incorrect frozen witness identity")
    for path in sorted(set(HERE.glob("witness-*.json")) | {mandatory}):
        result = verify_witness(json.loads(path.read_text()))
        if path == mandatory:
            need(result["normalized"] == result["raw_approx_continuum"] == "1/6",
                 "incorrect frozen ratios")
        print(path.name, json.dumps(result))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("case", nargs="?", help="k:cap or w0,w1,...:cap")
    p.add_argument("--mode", choices=MODES, default="anonymous")
    p.add_argument("--backend", default="cadical195")
    p.add_argument("--conflicts", type=int, default=0, help="0 = unlimited")
    p.add_argument("--no-anchor", action="store_true")
    p.add_argument("--proof", help="write the solver trace (DRAT text, optionally .gz)")
    p.add_argument("--dimacs", metavar="PATH")
    p.add_argument("--witness")
    p.add_argument("--verify-only", action="store_true")
    p.add_argument("--verify-proof", metavar="PATH")
    p.add_argument("--verify-witness", metavar="PATH")
    args = p.parse_args()
    if args.verify_only:
        verify_all()
    elif args.verify_proof:
        check_proof(args.case, args.mode, args.verify_proof, not args.no_anchor)
    elif args.verify_witness:
        print(json.dumps(verify_witness(json.loads(Path(args.verify_witness).read_text()))))
    elif args.dimacs and args.case:
        export_dimacs(args.case, args.mode, args.dimacs, not args.no_anchor)
    elif args.case:
        solve(args)
    else:
        p.error("supply a case or verification option")


if __name__ == "__main__":
    main()
