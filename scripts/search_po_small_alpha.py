#!/usr/bin/env python3
"""Generate with optional PySAT; replay with Python 3.10+ standard library only."""
import argparse
from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
import json
from pathlib import Path
import time

HERE = Path(__file__).resolve().parent
CASES = ((5, 3), (6, 3), (4, 3), (5, 4), (7, 4))
FROZEN = HERE / "po_witnesses.json"
SOURCE = HERE / "kfiber_witnesses.json"


def require(ok, why="verification failed"):
    if not ok:
        raise ValueError(why)


def profile(a, b, anon):
    return (min(a, b), max(a, b)) if anon else (a, b)


@cache
def masksets(k, m, relaxed):
    n = 1 << k
    sizes = [x.bit_count() for x in range(n)]
    small = [x for x in range(n) if sizes[x] <= m]
    cells = {}
    for a, b in product(range(n), repeat=2):
        c, u = a & b, a | b
        # Costs and hitting here are on K, not P. Labels outside the union
        # can be dropped from K without changing either the hits or P.
        if not relaxed:
            cell = {c | h: h for h in reversed(small)
                    if h & u == h and (not a or a & h) and (not b or b & h)}
        else:
            # Relaxation: cap only P minus common, and require hits from P.
            options = range(n) if relaxed == "present-exempt" and a and b else small
            cell = {c | h: h for h in options if h & (a ^ b) == h
                    and (not a or a & (c | h)) and (not b or b & (c | h))}
        cells[a, b] = dict(sorted(cell.items()))
    return cells


def sat_encoding(k, m, anon, relaxed):
    """Yield deterministic CNF; row-threshold gates express I1 and I2."""
    cells = masksets(k, m, relaxed)
    n = 1 << k
    nextvar = 0

    def fresh():
        nonlocal nextvar
        nextvar += 1
        return nextvar

    out = {}
    for (a, b), cell in cells.items():
        key = profile(a, b, anon)
        if key in out:
            continue
        row = out[key] = {p: fresh() for p in cell}
        opts = list(row.values())
        yield opts
        if len(opts) <= 5:
            for x, y in combinations(opts, 2):
                yield [-x, -y]
        else:
            last = None
            for x in opts[:-1]:
                nxt = fresh()
                yield [-x, nxt]
                if last is not None:
                    yield [-last, nxt]
                    yield [-x, -last]
                last = nxt
            yield [-opts[-1], -last]
    for agent, b in product(range(1 if anon else 2), range(n)):
        cells_row = [out[profile(a, b, anon) if agent == 0
                         else profile(b, a, anon)] for a in range(n)]
        menu = {p: fresh() for p in sorted(set().union(*cells_row))}
        for row in cells_row:
            for p, v in row.items():
                yield [-v, menu[p]]
        for a, row in enumerate(cells_row):
            if not row:
                continue
            # Higher scores are better in both coordinates.
            for mask, sign in ((a, 1), (n - 1 ^ a, -1)):
                buckets = defaultdict(list)
                for p, v in menu.items():
                    buckets[sign * (p & mask).bit_count()].append(v)
                ranks = [sign * (p & mask).bit_count() for p in row]
                gate = None
                for score in range(max(buckets), min(ranks), -1):
                    nxt = fresh()
                    if gate is not None:
                        yield [-gate, nxt]
                    for v in buckets[score]:
                        yield [-v, nxt]
                    for v, s in zip(row.values(), ranks):
                        if s == score - 1:
                            yield [-v, -nxt]
                    gate = nxt
    yield out


def generate(k, m, anon, relaxed, limit, backend):
    from pysat.solvers import Solver
    start = time.monotonic()
    with Solver(name=backend, with_proof=True) as solver:
        count = 0
        for obj in sat_encoding(k, m, anon, relaxed):
            if isinstance(obj, dict):
                out = obj
            else:
                solver.add_clause(obj)
                count += 1
        stats = dict(k=k, m=m, anonymous=anon, relaxed=relaxed,
                     clauses=count, variables=solver.nof_vars(), backend=backend)
        print("Encoded", stats, flush=True)
        if limit:
            solver.conf_budget(limit)
            result = solver.solve_limited()
        else:
            result = solver.solve()
        stats["solve_and_encode_seconds"] = round(time.monotonic() - start, 3)
        if result is None:
            return dict(stats, status="UNKNOWN")
        if result:
            model = {v for v in solver.get_model() if v > 0}
            n = 1 << k
            cells = masksets(k, m, relaxed)
            table = []
            for a, b in product(range(n), repeat=2):
                p, = [p for p, v in out[profile(a, b, anon)].items() if v in model]
                table.append(cells[a, b][p])
            return dict(stats, status="SAT", table=table)
        proof = [list(map(int, line.split()[:-1])) for line in solver.get_proof()
                 if not line.startswith("d")]
        if not proof or proof[-1]:
            proof.append([])  # Some backends omit the closing empty clause.
        return dict(stats, status="UNSAT", rup=proof)


def staged(a, b, h):
    return (a & b) | ((a | b) & h)


def inequalities(k, table):
    n = 1 << k
    p = [staged(a, b, table[a*n+b]) for a, b in product(range(n), repeat=2)]
    counts = [[0, 0] for _ in range(2)]
    witnesses = [[None, None] for _ in range(2)]
    for a, b in product(range(n), repeat=2):
        x = p[a*n+b]
        for i, own in enumerate((a, b)):
            u, f = (x & own).bit_count(), (x & ~own).bit_count()
            for d in range(n):
                y = p[d*n+b if i == 0 else a*n+d]
                v, g = (y & own).bit_count(), (y & ~own).bit_count()
                for j, fails in enumerate((u < v, f > g)):
                    if fails:
                        counts[i][j] += 1
                        if witnesses[i][j] is None:
                            witnesses[i][j] = [a, b, d, x, y, u, v, f, g]
    return counts, witnesses


def audit_source(raw):
    records = {}
    for key, table in raw.items():
        k, m = map(int, key.split(":")[0].split(","))
        if (k, m) not in {(5, 3), (6, 3)}:
            continue
        n = 1 << k
        require(len(table) == n*n, key)
        for a, b in product(range(n), repeat=2):
            h = table[a*n+b]
            require(0 <= h < n and h.bit_count() <= m, (key, a, b, h))
            require((not a or a & h) and (not b or b & h), (key, a, b, h))
        counts, witnesses = inequalities(k, table)
        records[key] = dict(counts=counts, first=witnesses)
    return records



class Rup:
    """Watched literals; accepted clauses accumulate, no solver or deletions."""
    def __init__(self, n):
        self.n = n
        self.watch = [[] for _ in range(2*n + 1)]
        self.value = [0]*(n + 1)
        self.trail = []
        self.root_done = 0
        self.unsat = False

    def val(self, lit):
        return self.value[lit] if lit > 0 else -self.value[-lit]

    def assign(self, lit):
        val = self.val(lit)
        if not val:
            self.value[abs(lit)] = 1 if lit > 0 else -1
            self.trail.append(lit)
        return val >= 0

    def propagate(self, offset):
        while offset < len(self.trail):
            dead = -self.trail[offset]
            offset += 1
            watch = self.watch[dead]
            i = 0
            while i < len(watch):
                clause = watch[i]
                if clause[0] != dead:
                    clause[0], clause[1] = clause[1], clause[0]
                other = clause[1]
                value = self.val(other)
                if value == 1:
                    i += 1
                    continue
                for j in range(2, len(clause)):
                    lit = clause[j]
                    if self.val(lit) != -1:
                        clause[0], clause[j] = lit, dead
                        watch[i] = watch[-1]
                        watch.pop()
                        self.watch[lit].append(clause)
                        break
                else:
                    if value == -1:
                        return False
                    self.assign(other)
                    i += 1
        return True

    def add(self, clause):
        if self.unsat:
            return
        c = list(dict.fromkeys(clause))
        if any(-lit in c for lit in c):
            return
        eligible = [i for i, lit in enumerate(c) if self.val(lit) != -1]
        if not eligible:
            self.unsat = True
        elif len(eligible) == 1:
            self.assign(c[eligible[0]])
            self.unsat = not self.propagate(self.root_done)
            self.root_done = len(self.trail)
        else:
            i, j = eligible[:2]
            c[0], c[i] = c[i], c[0]
            c[1], c[j] = c[j], c[1]
            self.watch[c[0]].append(c)
            self.watch[c[1]].append(c)

    def implies_by_rup(self, clause):
        if self.unsat:
            return True
        root = len(self.trail)
        clash = any(not self.assign(-lit) for lit in clause)
        clash = clash or not self.propagate(root)
        for lit in self.trail[root:]:
            self.value[abs(lit)] = 0
        del self.trail[root:]
        return clash


def check_rup(rec):
    k, m = rec["k"], rec["m"]
    stats = rec["variables"], rec["clauses"]
    checker = Rup(stats[0])
    count, biggest = 0, 0
    for clause in sat_encoding(k, m, rec["anonymous"], rec["relaxed"]):
        if isinstance(clause, dict):
            continue
        count += 1
        biggest = max(biggest, max(map(abs, clause), default=0))
        checker.add(clause)
    require((biggest, count) == stats, ("CNF dimensions", k, m, stats))
    proof = rec["rup"]
    require(proof and proof[-1] == [] and all(proof[:-1]), "missing or premature empty clause")
    for ix, clause in enumerate(proof, 1):
        require(all(type(lit) is int and 0 < abs(lit) <= checker.n for lit in clause),
                ("invalid RUP literal", ix))
        require(checker.implies_by_rup(clause), ("non-RUP addition", k, m, ix))
        checker.add(clause)
    require(checker.unsat, "proof did not refute CNF")
    return len(proof)


def check_table(rec):
    k, m, table = rec["k"], rec["m"], rec["table"]
    n = 1 << k
    require(not rec["relaxed"] and len(table) == n*n, "invalid witness kind or size")
    ratio = F(1)
    tight = None
    for a, b in product(range(n), repeat=2):
        h = table[a*n+b]
        require(type(h) is int and 0 <= h < n and h.bit_count() <= m,
                ("budget", a, b, h))
        if rec["anonymous"]:
            require(table[b*n+a] == h, ("asymmetry", a, b))
        for i, own in enumerate((a, b)):
            if own:
                frac = F((own & h).bit_count(), own.bit_count())
                require(frac > 0, ("missing hit", a, b, i))
                if frac < ratio:
                    ratio, tight = frac, [a, b, i, h]
    counts, examples = inequalities(k, table)
    require(counts == [[0, 0], [0, 0]], examples)
    return ratio, tight


def scan(k, table, slabs, alpha):
    """Exact clipped lengths of each slab-label atom, in common-first order."""
    remain = alpha
    n = 1 << k
    out = [[F(0)] * k for row in slabs]
    visits = []
    for tier in range(3):
        for j, (width, a, b) in enumerate(slabs):
            c, u = a & b, a | b
            p = staged(a, b, table[a*n+b])
            mask = (c, p & ~c, u & ~p)[tier]
            count = mask.bit_count()
            if not count or not remain:
                continue
            spread = min(width, remain / count)
            visits.append((tier, j, spread, width))
            for i in range(k):
                if mask >> i & 1:
                    out[j][i] = spread
            remain -= spread * count
    return out, visits


def measure(slabs, out, i=None, kind=None):
    total = F(0)
    for (_, a, b), row in zip(slabs, out):
        mask = (a, b)[i] if i is not None else (
            a & b if kind == "common" else a | b if kind == "union" else -1)
        total += sum(val for j, val in enumerate(row) if mask >> j & 1)
    return total


def slab_suite(k, m, table, ratio):
    """Finite exact integration stress tests, not the continuum proof."""
    from random import Random
    rnd = Random(8391 + k)
    n = 1 << k
    widths = [F(2, 7*k), F(1, 7*k), F(4, 7*k)]
    # Fixed profiles force common, retained, and residual and fractional cutoffs.
    profiles = [[(n-1, n-1)]*3, [(n-1, 0)]*3, [(0, 0)]*3,
                [(1, 2), (1, 1), (0, 0)]]
    profiles += [[(rnd.randrange(n), rnd.randrange(n)) for _ in widths]
                 for _ in range(120)]
    tested, clipped = 0, set()
    budgets = sorted({F(1, 2), F(3, 5), F(m, k), F(2*m+1, 2*k),
                      F(1, 13), F(1, 3)})
    for alpha, p in product(budgets, profiles):
        slabs = [(w, a, b) for w, (a, b) in zip(widths, p)]
        mass = [[w]*k for w in widths]
        truth, visits = scan(k, table, slabs, alpha)
        clipped.update(t for t, _, span, width in visits if span < width)
        for kind in ("union", "common"):
            require(measure(slabs, truth, kind=kind)
                    == min(alpha, measure(slabs, mass, kind=kind)), ("PO", p, alpha, kind))
        require(measure(slabs, truth) == measure(slabs, truth, kind="union"),
                ("selected unapproved", p, alpha))
        for i in range(2):
            u = measure(slabs, truth, i)
            if alpha >= F(m, k):
                require(u >= min(alpha, ratio)*measure(slabs, mass, i),
                        ("continuum guarantee", p, alpha, i))
            deviations = [tuple(rnd.randrange(n) for _ in widths) for _ in range(3)]
            for j in range(len(widths)):
                deviations += [tuple(d if l == j else p[l][i] for l in range(len(widths)))
                               for d in (0, 1, n-1)]
            for devi in deviations:
                q = [(w, d, b) if i == 0 else (w, a, d)
                     for (w, a, b), d in zip(slabs, devi)]
                lie, _ = scan(k, table, q, alpha)
                require(u >= measure(slabs, lie, i), ("slab DSIC", p, devi, alpha, i))
                tested += 1
    require(clipped == {0, 1, 2}, ("missing tier coverage", clipped))
    return tested, sorted(clipped)



def embed_failures(source, audit):
    """Lift each first mask violation to a rational, nonempty-report deviation."""
    traces = {}
    for key, res in sorted(audit.items()):
        k, m = map(int, key.split(":")[0].split(","))
        n, alpha, table = 1 << k, F(m, k), source[key]
        for i, failures in enumerate(res["first"]):
            def pair(own, opp):
                return (own, opp) if i == 0 else (opp, own)

            for which, (a, b, d, x, y, u, v, f, g) in enumerate(failures):
                other = (b, a)[i]
                if which == 0:
                    width = (alpha + 1) / (2*k)
                    block = pair(0, n-1)
                    p = staged(*block, table[block[0]*n+block[1]]).bit_count()
                    eps = min((F(1, k)-width)/2, (alpha-p*width)/(2*k))
                    truth = [(width, *block), (eps, a, b)]
                    devi = [(width, *block), (eps, *pair(d, other))]
                    expected = eps*u, eps*v
                else:
                    eps = min(alpha, 1-alpha) / (4*k*(k+3))
                    width = (alpha-(k+1)*eps)/k
                    tail = [((k+2)*eps, *pair(1, 0)), (width, n-1, n-1)]
                    truth = [(eps, a, b), *tail]
                    devi = [(eps, *pair(d, other)), *tail]
                    expected = alpha-eps*f, alpha-eps*g
                leftover = F(1, k) - sum(w for w, _, _ in truth)
                require(eps > 0 and leftover > 0, ("padding", key, i, which))
                truth.append((leftover, 0, 0))
                devi.append((leftover, 0, 0))
                for profile_slabs in (truth, devi):
                    require(all(w > 0 for w, _, _ in profile_slabs)
                            and all(any(s[i+1] for s in profile_slabs) for i in range(2)),
                            ("invalid continuum profile", profile_slabs))
                out, _ = scan(k, table, truth, alpha)
                lie, _ = scan(k, table, devi, alpha)
                util = measure(truth, out, i), measure(truth, lie, i)
                require(util == expected and util[0] < util[1], ("not profitable", key, i, which))
                traces[f"{key}/agent-{i+1}/I{which+1}"] = {
                    "slabs": [[str(w), a, b] for w, a, b in truth],
                    "report": [[str(w), a, b] for w, a, b in devi],
                    "utility": list(map(str, util)),
                }
    return traces


def verify_all():
    from gzip import open as gzip_open
    frozen = json.loads(FROZEN.read_text())
    require(frozen["format"] == 1, "unsupported format")
    src, audit = frozen["source_tables"], frozen["source_audit"]
    require(audit_source(src) == audit, "frozen input audit mismatch")
    traces = embed_failures(src, audit)
    require(traces == frozen["slab_counterexamples"], "frozen continuum trace mismatch")
    for key, res in sorted(audit.items()):
        print(f"{key}: violations (I1,I2) by agent = {res['counts']}", flush=True)
    print(f"Frozen-rule continuum manipulations: {len(traces)} exact slab traces", flush=True)

    keys = set()
    for rec in frozen["witnesses"]:
        k, m, anon = rec["k"], rec["m"], rec["anonymous"]
        ratio, where = check_table(rec)
        require(str(ratio) == rec["hitting_ratio"] and where == rec["tight_hitting_profile"],
                "frozen ratio mismatch")
        tested, clipped = slab_suite(k, m, rec["table"], ratio)
        keys.add((k, m, anon))
        print(f"SAT ({k},{m}) anonymous={anon}: hitting ratio {ratio}, "
              f"{2*(1 << k)**3} checks per inequality; "
              f"{tested} exact slab deviations, clipped tiers {clipped}", flush=True)
    require(keys == {(k, m, anon) for k, m in ((4, 3), (5, 4)) for anon in (True, False)},
            "incomplete witness set")

    with gzip_open(HERE / "po_certificates.json.gz", "rt", encoding="utf-8") as f:
        bundle = json.load(f)
    require(bundle["format"] == 1, "unsupported proof format")
    verified = set()
    for rec in bundle["proofs"]:
        k, m, mode = rec["k"], rec["m"], rec["relaxed"]
        key = k, m, mode
        require(rec["status"] == "UNSAT" and not rec["anonymous"] and key not in verified,
                "invalid or duplicate proof")
        additions = check_rup(rec)
        verified.add(key)
        print(f"UNSAT ({k},{m}) ordered, {mode or 'strict K'}: {additions} RUP additions",
              flush=True)
    require(verified == {(k, m, mode) for k, m in ((5, 3), (6, 3))
                         for mode in (False, "present-exempt")}, "incomplete proof set")
    print("Verified all frozen artifacts. The (7,4) search bounds are not proofs.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--verify-only", action="store_true")
    group.add_argument("--audit-source", action="store_true")
    group.add_argument("--search", nargs=2, type=int, metavar=("K", "M"))
    parser.add_argument("--anonymous", action="store_true")
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--relaxed", action="store_true")
    modes.add_argument("--present-exempt", action="store_true")
    parser.add_argument("--limit", type=int, default=0)
    parser.add_argument("--backend", default="g4")
    args = parser.parse_args()
    if args.audit_source:
        print(json.dumps(audit_source(json.loads(SOURCE.read_text())), indent=2))
    elif args.search:
        k, m = args.search
        rec = generate(k, m, args.anonymous, "present-exempt" if args.present_exempt else args.relaxed, args.limit, args.backend)
        key = f'{k},{m}-{"anon" if args.anonymous else "ordered"}'
        if args.relaxed:
            key += "-relaxed"
        if args.present_exempt:
            key += "-present-exempt"
        output = HERE / f"result-{key}.json"
        output.write_text(json.dumps(rec, separators=(",", ":")) + "\n")
        print(output, rec["status"], rec["solve_and_encode_seconds"],
              f"{len(rec.get('rup', []))} RUP additions", flush=True)
    else:
        verify_all()


if __name__ == "__main__":
    main()
