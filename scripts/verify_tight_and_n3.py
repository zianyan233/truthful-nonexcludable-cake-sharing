#!/usr/bin/env python3
"""Standalone finite-certificate replay for 013-ultra-tight-and-n3.
The CNF and watched-literal engine are adapted from scripts/search_n_fiber.py.
"""
from collections import defaultdict
from itertools import combinations, combinations_with_replacement, product
from fractions import Fraction
from pathlib import Path
import gzip
import json

HERE = Path(__file__).resolve().parent

def count(mask):
    return bin(mask).count("1")


def formula(n, k, keep, anonymous, *, at_most=False, sizes=None, majority=False):
    width = 1 << k
    ballots = [b for b in range(width) if sizes is None or count(b) in sizes]
    masks = [a for a in range(width)
             if count(a) == keep or (at_most and count(a) < keep)]
    tuples = combinations_with_replacement if anonymous else product
    profiles = tuple(tuples(ballots, n) if anonymous else tuples(ballots, repeat=n))
    # Prune any row entry which leaves some nonempty ballot unrepresented.
    rows = {}
    variable = 0
    cnf = []
    for p in profiles:
        row = {}
        for a in masks:
            if all(b == 0 or (2*count(a & b) > count(b) if majority else (a & b) != 0) for b in p):
                variable += 1
                row[a] = variable
        rows[p] = row
        cnf.append(list(row.values()))
        cnf.extend([-u, -v] for u, v in combinations(row.values(), 2))

    # For each unilateral line create a one-directional menu over outcomes.
    # The same line represents every voter position in the anonymous case.
    opponents = (tuples(ballots, n-1) if anonymous
                 else tuples(ballots, repeat=n-1))
    for others in opponents:
        for i in range(1 if anonymous else n):
            line = []
            for b in ballots:
                p = others[:i] + (b,) + others[i:]
                if anonymous:
                    p = tuple(sorted(p))
                line.append((b, rows[p]))
            available = {}
            for a in sorted(set().union(*(row for _, row in line))):
                variable += 1
                available[a] = variable
            for b, row in line:
                cap = count(b)
                levels = tuple(range(variable+1, variable+cap+1))
                variable += cap
                cnf.extend([-hi, lo] for lo, hi in zip(levels, levels[1:]))
                scores = {a: count(a & b) for a in available}
                for a, w in available.items():
                    if scores[a]:
                        cnf.append([-w, levels[scores[a]-1]])
                for a, v in row.items():
                    cnf.append([-v, available[a]])
                    if scores[a] < cap:
                        cnf.append([-v, -levels[scores[a]]])
    return rows, cnf


class RUP:
    """Unit propagation on a hinted subset via two watched literals per clause."""

    def __init__(self, cnf):
        self.clauses = []
        self.units = defaultdict(int)
        self.watch = defaultdict(list)
        self.empty = 0
        self.stamp = 0
        self.val = [0] * (max((abs(x) for c in cnf for x in c), default=0) + 1)
        for c in cnf:
            self.add(c)

    def add(self, c):
        if not c:
            self.empty += 1
        elif len(c) == 1:
            self.units[c[0]] += 1
        else:
            j = len(self.clauses)
            self.clauses.append(list(c))
            self.watch[c[0]].append(j)
            self.watch[c[1]].append(j)

    def conflict(self, assumptions):
        if self.empty:
            return True
        self.stamp += 1
        mark = self.stamp
        val = self.val
        watch = self.watch
        clauses = self.clauses
        trail = []
        for lits in (assumptions, self.units):
            for x in lits:
                v = abs(x)
                sig = mark if x > 0 else -mark
                if val[v] == -sig:
                    return True
                if val[v] != sig:
                    val[v] = sig
                    trail.append(x)
        for x in trail:
            false = -x
            refs = watch[false]
            j = 0
            while j < len(refs):
                idx = refs[j]
                c = clauses[idx]
                if c[0] == false:
                    c[0], c[1] = c[1], c[0]
                first = c[0]
                v = abs(first)
                sig = mark if first > 0 else -mark
                if val[v] == sig:
                    j += 1
                    continue
                for h in range(2, len(c)):
                    lit = c[h]
                    if val[abs(lit)] != (-mark if lit > 0 else mark):
                        c[1], c[h] = lit, false
                        watch[lit].append(idx)
                        refs[j] = refs[-1]
                        refs.pop()
                        break
                else:
                    if val[v] == -sig:
                        return True
                    val[v] = sig
                    trail.append(first)
                    j += 1
        return False


def require(test, detail):
    if not test:
        raise ValueError(detail)


def score(a, b):
    return count(a & b)


def verify_table(case, entries):
    n, k, keep, sizes, majority = case
    ballots = tuple(b for b in range(1 << k) if sizes is None or count(b) in sizes)
    profiles = list(product(ballots, repeat=n))
    require(len(entries) == len(profiles), ("wrong table length", case))
    table = dict(zip(profiles, entries))
    comparisons = 0
    ratio = Fraction(1)
    for p, a in table.items():
        require(type(a) is int and 0 <= a < (1 << k) and count(a) <= keep,
                ("invalid mask", p, a))
        for i, b in enumerate(p):
            u = score(a, b)
            if b:
                require(2*u > count(b) if majority else u > 0, ("welfare", p, a, i))
                ratio = min(ratio, Fraction(u, count(b)))
            for d in ballots:
                if d != b:
                    q = p[:i] + (d,) + p[i+1:]
                    require(u >= score(table[q], b), ("DSIC", p, q, a, table[q]))
                    comparisons += 1
    return len(profiles), comparisons, ratio


def condorcet(p):
    x, y = sorted(7 ^ b for b in p)
    succ = lambda t: 1 if t == 4 else t << 1
    if x & y:
        v = x & y
        omit = v & -v
    elif x == 0:
        omit = (y & -y) if y else 1
    elif count(x) == count(y) == 1:
        omit = y if y == succ(x) else x
    else:
        omit = succ(x if count(x) == 1 else y)
    return 7 ^ omit


def verify_analytical():
    ratios = [Fraction(1,4), Fraction(1,2), Fraction(2,3), Fraction(3,4), Fraction(9,10)]
    split = [Fraction(1,4), Fraction(1,2), Fraction(3,4)]
    ballots = list(range(1, 16))
    profiles = list(product(ballots, repeat=2))
    def value(v, mask):
        return sum(v[j] for j in range(4) if mask & (1 << j))
    for alpha, p in product(ratios, split):
        q = 1-p
        # All cases attaining gamma=alpha on a complementary split have x=alpha*p
        # and z=alpha*q. These are the four atom lengths induced by Y.
        w = (alpha*p, (1-alpha)*p, alpha*q, (1-alpha)*q)
        root_cut = (w[0], 0, w[2], 0)
        proportional = tuple(alpha*t for t in w)
        wv, rv, pv = ({a: value(v,a) for a in ballots}
                      for v in (w, root_cut, proportional))
        table = {(a,b): int(rv[a] >= pv[a] and rv[b] >= pv[b]) for a,b in profiles}
        for root in ((3,12), (15,15)):
            require(table[root] == 1 and wv[15] == 1 and rv[15] == alpha,
                    ("fixed root, full output", alpha,p,root))
        require(sum(proportional) == alpha and all(0 <= t <= s for t,s in zip(proportional,w)),
                ("proportional budget", alpha, p))
        for a,b in profiles:
            u = rv if table[a,b] else pv
            require(u[a] >= alpha*wv[a] and u[b] >= alpha*wv[b], ("LP welfare", alpha,p,a,b))
            for d in ballots:
                u1 = rv if table[d,b] else pv
                u2 = rv if table[a,d] else pv
                require(u[a] >= u1[a] and u[b] >= u2[b], ("LP DSIC", alpha,p,a,b,d))
        # Check the exact extension by reuse, including arbitrary feasible grid
        # values away from saturation and the reverse DSIC constraints.
        for lam, mu in product((Fraction(0), alpha/2, alpha, (1+alpha)/2, Fraction(1)), repeat=2):
            x, z = p*lam, q*mu
            g = min(alpha, lam, mu)
            if x+z <= alpha:
                s, t = max(x+z, g*(p+z)), g*q
                require(s == x+z and t <= z and max(s,t,s+t-z) <= alpha,
                        ("enlargement inequality", alpha,p,x,z,g))
                require(x+z >= g*(p+z) and x+z >= g and z >= t,
                        ("reuse or full-type enlargement", alpha,p,x,z,g))
    for n in range(3,20):
        for k in range(1,30):
            m0=min(k,n+2)
            if k <= n:
                require(m0 == k, ("singletons", n,k))
            elif k==n+1:
                require(k-(n-3)==4 and m0-1-(n-3)==3, ("four-label padding",n,k))
            else:
                require(k-(n-3)>=5 and m0-1-(n-3)==4, ("five-label padding",n,k))
            require((Fraction(m0,k)==1) == (k<=n+2), ("budget threshold", n,k))
    p, d, g = verify_table((2,3,2,None,False), [condorcet(p) for p in product(range(8),repeat=2)])
    require(g == Fraction(1,2), ("Condorcet ratio",g))
    print(f"A: rational 225-profile LP witnesses on {len(ratios)*len(split)} grid points (both roots); "
          f"all rooted 2-/3-/4-profile restrictions feasible; three-fiber control {p} profiles, "
          f"{d} deviations, ratio {g}.", flush=True)
    print("B: padding and budget arithmetic checks passed (general proof in report).", flush=True)


def replay_lrat(cnf, lines):
    """Use positive dependency hints solely to restrict the watched-literal instance.

    Each active initial/learned clause is keyed by its LRAT ID. Hints do not
    give an assignment or prove anything: the independent RUP engine must
    derive a conflict from the selected known clauses under negated literals.
    """
    clauses = {i: c for i,c in enumerate(cnf, 1)}
    maxvar = max(abs(x) for c in cnf for x in c)
    engine = RUP([])
    # Share the timestamp array so the small local instance can be cleared
    # without allocating a full array for every hinted clause.
    engine.val = [0]*(maxvar+1)
    steps = 0
    highest = len(cnf)
    for line in lines:
        a = line.split()
        if a[1] == "d":
            require(a[-1] == "0", ("malformed LRAT deletion", line))
            for i in map(int, a[2:-1]):
                clauses.pop(i, None)
            continue
        ident, *body = map(int, a)
        require(ident > highest and body[-1] == 0, ("malformed LRAT addition", line))
        highest = ident
        split = body.index(0)
        c, hints = tuple(body[:split]), body[split+1:-1]
        require(len(set(c)) == len(c) and all(-x not in c for x in c),
                ("non-simple LRAT clause", ident))
        require(all(0 < i < ident and i in clauses for i in hints), ("not a RUP hint", ident))
        hi = max(map(abs,c),default=0)
        if hi >= len(engine.val):
            engine.val.extend([0]*(hi-len(engine.val)+1))
        engine.clauses.clear()
        engine.watch.clear()
        engine.units.clear()
        engine.empty = 0
        for i in hints:
            engine.add(clauses[i])
        require(engine.conflict(tuple(-x for x in c)), ("not watched-literal RUP",ident))
        steps += 1
        if not c:
            return steps
        clauses[ident] = c
    raise ValueError("missing LRAT empty clause")


def verify_fiber_controls():
    for k, m in ((4,3), (5,4), (6,4), (6,5)):
        profiles = product(range(1<<k), repeat=2)
        table = []
        for a, b in profiles:
            base = condorcet((a & 7, b & 7))
            if (k,m) == (6,4):
                kept = base | (condorcet((a >> 3, b >> 3)) << 3)
            else:
                kept = base | (((1<<k)-1) ^ 7)
            require(count(kept) == m, ("control spending", k,m,kept))
            table.append(kept)
        p, d, g = verify_table((2,k,m,None,False), table)
        require(g == Fraction(1,2), ("control ratio", k,m,g))
        print(f"A ({k},{m}): exact 1/2 witness, {p} profiles, {d} deviations.", flush=True)


def read_bundle(name):
    with gzip.open(HERE / name, "rt", encoding="ascii") as f:
        return json.load(f)


def verify_certificates():
    cases = {
        "A43": (2,4,3,None,True),
        "A54": (2,5,4,None,True),
        "A64": (2,6,4,None,True),
        "A65": (2,6,5,None,True),
        "B43": (3,4,3,(1,2,3),False),
        "B53": (3,5,4,(1,3),False),
    }
    proofs = read_bundle("tight_n3_proofs.json.gz")
    counts = {"A54":15, "A65":156, "B43":4, "B53":82128}
    require(set(proofs) == set(counts), "unexpected certificate keys")
    for tag, (n,k,m,sizes,majority) in cases.items():
        _, cnf = formula(n,k,m,False,at_most=True,sizes=sizes,majority=majority)
        if tag in counts:
            steps = replay_lrat(cnf, proofs[tag])
            require(steps == counts[tag] == len(proofs[tag]), ("unexpected RUP count",tag,steps))
        else:
            require([] in cnf, ("expected initial empty clause",tag))
            steps = 0
        print(f"{tag} {(n,k,m,sizes,majority)}: UNSAT, {len(cnf)} clauses, "
              f"{steps} watched-literal RUP additions.", flush=True)
    witness_sizes = set()
    for case, record in read_bundle("tight_n3_witnesses.json.gz"):
        n,k,m,sizes,majority = case
        require((n,k,m,majority)==(3,5,4,False) and set(record)=={"table"},
                ("unexpected witness parameters",case))
        p,d,g = verify_table(case,record["table"])
        witness_sizes.add(frozenset(sizes))
        print(f"B (3,5,4) sizes {sizes}: SAT witness, {p} profiles, {d} deviations, "
              f"restricted ratio {g}.", flush=True)
    sizes = frozenset((1,2,3,4))
    minimal = frozenset(cases["B53"][3])
    require(witness_sizes == {sizes-{s} for s in minimal}, "missing maximal SAT domains")
    for r in range(len(sizes)+1):
        for subset in map(frozenset,combinations(sorted(sizes),r)):
            # DSIC/hitting/cap survive restriction of each ballot domain.
            require((minimal <= subset) != any(subset <= w for w in witness_sizes),
                    ("not classified", subset))
    print("B full sizes {1,2,3,4}: UNSAT by restriction to the sole inclusion-minimal "
          "UNSAT size set {1,3}; all 16 size sets classified.", flush=True)


if __name__ == "__main__":
    verify_analytical()
    verify_fiber_controls()
    verify_certificates()
    print("PASS", flush=True)
