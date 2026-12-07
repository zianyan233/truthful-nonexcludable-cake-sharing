#!/usr/bin/env python3
"""Exact two-agent whole-atom SAT and divisible-atom rational linear solver."""
import argparse
import gzip
import json
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent / ".deps"))


def types(m):
    return range(1, 1 << m)


def utility(x, mask):
    return sum(v for j, v in enumerate(x) if mask >> j & 1)


def verify(m, b, table, positive=True):
    """Independent verifier: every budget, PO, and directed weak-DSIC check."""
    ts = types(m)
    assert set(table) == set(product(ts, repeat=2))
    ratio, witness = F(1), None
    for (a, d), x in table.items():
        assert len(x) == m and all(0 <= v <= 1 for v in x) and sum(x) <= b
        assert utility(x, a & d) == min(b, (a & d).bit_count())
        assert utility(x, a | d) == min(b, (a | d).bit_count())
        for i, t in enumerate((a, d)):
            u = utility(x, t)
            r = F(u) / t.bit_count()
            if witness is None or r < ratio:
                ratio, witness = r, (a, d, i + 1)
            for s in ts:
                q = (s, d) if i == 0 else (a, s)
                assert u >= utility(table[q], t), ("DSIC", (a, d), i + 1, s)
    assert not positive or ratio > 0, (ratio, witness)
    return ratio


def atom_cnf(m, b):
    ts = types(m)
    cls, options = [], {}
    nvars = 0

    def fresh():
        nonlocal nvars
        nvars += 1
        return nvars

    for a, d in product(ts, repeat=2):
        common, union = a & d, a | d
        choices = [x for x in range(1 << m)
                   if not (x & ~union) and x & a and x & d
                   and x.bit_count() == min(b, union.bit_count())
                   and (x & common).bit_count() == min(b, common.bit_count())]
        if not choices:
            return [[]], {}
        opts = options[a, d] = [(x, fresh()) for x in choices]
        cls.append([v for _, v in opts])
        cls.extend([-v, -w] for (_, v), (_, w) in combinations(opts, 2))

    # A lie giving at least k forces some truthful outcome giving at least k.
    for i, opp, t in product(range(2), ts, ts):
        p = (t, opp) if i == 0 else (opp, t)
        opts = options[p]
        for k in range(min((x & t).bit_count() for x, _ in opts) + 1,
                       min(b, t.bit_count()) + 1):
            good = [v for x, v in opts if (x & t).bit_count() >= k]
            for s in ts:
                if s == t:
                    continue
                q = (s, opp) if i == 0 else (opp, s)
                cls.extend([-v, *good] for x, v in options[q] if (x & t).bit_count() >= k)
    return cls, options


class RUP:
    """Check reverse unit propagation using two watched literals.

    Deletions can be ignored: retaining previously derived clauses is sound.
    The SAT backend proposes clauses; only this checker accepts the proof.
    """
    def __init__(self, clauses):
        from collections import defaultdict
        self.watch = defaultdict(list)
        self.units = []
        self.empty = False
        for c in clauses:
            self.add(c)

    def add(self, c):
        c = list(c)
        if not c:
            self.empty = True
        elif len(c) == 1:
            self.units.append(c[0])
        else:
            self.watch[c[0]].append(c)
            self.watch[c[1]].append(c)

    def implies(self, clause):
        if self.empty:
            return True
        values, trail = set(), []
        def enqueue(lit):
            if -lit in values:
                return False
            if lit not in values:
                values.add(lit)
                trail.append(lit)
            return True
        for lit in self.units:
            if not enqueue(lit):
                return True
        for lit in clause:
            if not enqueue(-lit):
                return True
        for lit in trail:  # queue: the loop also visits appended units
            false = -lit
            watch = self.watch[false]
            i = 0
            while i < len(watch):
                c = watch[i]
                if c[0] == false:
                    c[0], c[1] = c[1], c[0]
                assert c[1] == false
                if c[0] in values:
                    i += 1
                    continue
                j = next((j for j in range(2, len(c)) if -c[j] not in values), None)
                if j is not None:
                    c[1], c[j] = c[j], c[1]
                    self.watch[c[1]].append(c)
                    watch[i] = watch[-1]
                    watch.pop()
                else:
                    if not enqueue(c[0]):
                        return True
                    i += 1
        return False


def check_certificate(clauses, options, cert):
    kind, data = cert
    if kind == "UNSAT":
        checker = RUP(clauses)
        for c in data:
            assert checker.implies(c), ("unverified proof clause", c)
            checker.add(c)
        assert checker.empty, "no checked empty clause"
        return f"UNSAT VERIFIED (RUP; {len(data)} clauses)", None
    assert kind == "SAT"
    chosen = set(data)
    assert all(any((v > 0) == (abs(v) in chosen) for v in c) for c in clauses)
    table = {}
    m = max(max(p).bit_length() for p in options)
    for p, opts in options.items():
        x, = [x for x, v in opts if v in chosen]
        table[p] = tuple(x >> j & 1 for j in range(m))
    return "SAT", table


def find_certificate(clauses):
    from pysat.solvers import Glucose3
    with Glucose3(bootstrap_with=clauses, with_proof=True) as solver:
        if solver.solve():
            return "SAT", [v for v in solver.get_model() if v > 0]
        proof = []
        for line in solver.get_proof():
            words = line.split()
            if words[0] == "d":
                continue
            assert words[-1] == "0"
            proof.append(tuple(dict.fromkeys(map(int, words[:-1]))))
        return "UNSAT", proof


def integral(m, b, certs, regenerate):
    clauses, options = atom_cnf(m, b)
    if not clauses[0]:
        return "UNSAT VERIFIED (disjoint singleton obstruction)", None
    key = f"{m},{b}"
    if regenerate or key not in certs:
        certs[key] = find_certificate(clauses)
    return check_certificate(clauses, options, certs[key])


def dictatorship(m, b, a, d):
    """First optimize a, then d, then fixed label order, never buy unvalued mass."""
    b = F(b)
    x = [F(0)] * m
    for j in sorted(range(m), key=lambda j: (-(a >> j & 1), -(d >> j & 1), j)):
        if (a | d) >> j & 1:
            x[j] = min(1, b)
            b -= x[j]
    return x


def divisible_witness(m, b):
    table = {}
    for a, d in product(types(m), repeat=2):
        x, y = dictatorship(m, b, a, d), dictatorship(m, b, d, a)
        table[a, d] = tuple((u + v) / 2 for u, v in zip(x, y))
    assert verify(m, b, table) >= F(b, 2 * m)
    return "SAT (half of each priority dictatorship)", table


def add(xs):
    xs = [str(x) for x in xs if x != 0]
    if not xs:
        return "0"
    return xs[0] if len(xs) == 1 else "(+ " + " ".join(xs) + ")"


def frac_literal(x):
    x = F(x)
    return str(x.numerator) if x.denominator == 1 else f"(/ {x.numerator} {x.denominator})"


def linear_solver(m, b, timeout):
    import z3
    ts = types(m)
    rows, profiles = [], {}
    b = F(b)
    for a, d in product(ts, repeat=2):
        c, u = a & d, a | d
        groups = [(c, min(b, c.bit_count())), (u ^ c, min(b, u.bit_count()) - min(b, c.bit_count()))]
        x = [0] * m
        for mask, mass in groups:
            js = [j for j in range(m) if mask >> j & 1]
            if not js:
                continue
            if mass == 0 or mass == len(js):
                for j in js:
                    x[j] = int(mass != 0)
            else:
                for j in js:
                    v = x[j] = f"x_{a}_{d}_{j}"
                    rows.extend([f"(declare-const {v} Real)", f"(assert (<= 0 {v}))", f"(assert (<= {v} 1))"])
                rows.append(f"(assert (= {add(x[j] for j in js)} {frac_literal(mass)}))")
        profiles[a, d] = x, groups

    def expr(x, t):
        return add(x[j] for j in range(m) if t >> j & 1)

    def bounds(groups, t):
        return (sum(max(0, mass - (mask & ~t).bit_count()) for mask, mass in groups),
                sum(min(mass, (mask & t).bit_count()) for mask, mass in groups))

    for (a, d), (x, groups) in profiles.items():
        for i, t in enumerate((a, d)):
            lo, _ = bounds(groups, t)
            lhs = expr(x, t)
            if not lo:
                rows.append(f"(assert (> {lhs} 0))")
            for s in ts:
                if s == t:
                    continue
                q = (s, d) if i == 0 else (a, s)
                y, other_groups = profiles[q]
                _, hi = bounds(other_groups, t)
                if hi > lo:
                    rows.append(f"(assert (>= {lhs} {expr(y, t)}))")
    solver = z3.SolverFor("QF_LRA")
    solver.set(timeout=timeout)
    solver.from_string("\n".join(rows))
    result = solver.check()
    if result != z3.sat:
        return ("UNSAT" if result == z3.unsat else "UNKNOWN: " + solver.reason_unknown()), None
    model = solver.model()

    def val(v):
        return F(v) if isinstance(v, int) else model.eval(z3.Real(v)).as_fraction()

    table = {p: tuple(map(val, x)) for p, (x, _) in profiles.items()}
    return "SAT", table


def omit3(a, d):
    x, y = 7 ^ a, 7 ^ d
    if x & y:
        omit = (x & y) & -(x & y)
    elif not x or not y:
        omit = ((x | y) & -(x | y)) or 1
    elif x.bit_count() == y.bit_count() == 1:
        omit = x if (y.bit_length() % 3) == x.bit_length() - 1 else y
    else:
        single = x if x.bit_count() == 1 else y
        omit = 1 << (single.bit_length() % 3)
    return 7 ^ omit


def stage(a, d):
    return a & d, (a & d) | ((a | d) & omit3(a, d)), a | d


def verify_local():
    count = 0
    for a, d, s in product(range(8), repeat=3):
        x, y = omit3(a, d), omit3(s, d)
        assert (a & x).bit_count() >= (a & y).bit_count()
        assert (a & x).bit_count() * 2 >= a.bit_count()
        assert x.bit_count() == 2
        assert (x & (a | d)).bit_count() == min(2, (a | d).bit_count())
        assert (x & (a & d)).bit_count() == min(2, (a & d).bit_count())
        for p, q in zip(stage(a, d), stage(s, d)):
            assert (p & a).bit_count() >= (q & a).bit_count()
            assert (p & ~a).bit_count() <= (q & ~a).bit_count()
        assert stage(a, d) == stage(d, a)
        count += 1
    return count


def fiber_prefix(m, b, a, d):
    groups = [stage((a >> j) & 7, (d >> j) & 7) for j in range(0, m, 3)]
    x = [F(0)] * m
    b = F(b)
    for tier in range(3):
        for g, masks in enumerate(groups):
            mask = masks[tier] ^ (masks[tier-1] if tier else 0)
            n = mask.bit_count()
            if n:
                portion = min(F(1), b / n)
                b -= portion * n
                for j in range(3):
                    if mask >> j & 1:
                        x[3*g + j] = portion
    return tuple(x)


def plain_top(m, b, a, d):
    kept = sum(omit3((a >> j) & 7, (d >> j) & 7) << j for j in range(0, m, 3))
    union = a | d
    x = kept & union
    for label, g in product(range(3), range(m // 3)):  # physical left-to-right
        if x.bit_count() == b:
            break
        x |= union & (1 << (3*g + label))
    return x


def check_repairs():
    for b in (F(4), F(9, 2), F(5)):
        table = {(a, d): fiber_prefix(6, b, a, d) for a, d in product(types(6), repeat=2)}
        ratio = verify(6, b, table)
        assert ratio >= F(1, 2)
        print(f"continuum prefix on two equal slabs m=6 b={b}: VERIFIED ratio={ratio}", flush=True)
    a, d = 15, 23
    x, y = plain_top(6, 4, a, d), 15
    us = lambda mask: ((a & mask).bit_count(), (d & mask).bit_count())
    before, after = us(x), us(y)
    assert x == 30 and y.bit_count() == 4 and before == (3, 3) and after == (4, 3)
    print(f"plain physical top-up: PO failure m=6 b=4 reports=({a},{d}) "
          f"outcomes={x}->{y} utilities={before}->{after}", flush=True)
    a, d, lie = 120, 7, 121
    x, y = plain_top(9, 6, a, d), plain_top(9, 6, lie, d)
    ux, uy = (x & a).bit_count(), (y & a).bit_count()
    assert (x, y, ux, uy) == (119, 125, 3, 4)
    print(f"plain physical top-up: DSIC failure m=9 b=6 reports=({a},{d}) "
          f"agent1_lie={lie} outcomes={x}->{y} true_utility={ux}->{uy}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--case", nargs=2, type=int, metavar=("M", "B"))
    parser.add_argument("--mode", choices=("both", "integral", "divisible", "lp"), default="both")
    parser.add_argument("--timeout-ms", type=int, default=30000, help="per case, optional LP only")
    parser.add_argument("--regenerate-certificates", action="store_true",
                        help="search with Glucose3 (requires python-sat) and refresh bundled certificates")
    args = parser.parse_args()
    if args.case and not (2 <= args.case[0] and 1 <= args.case[1] < args.case[0]):
        parser.error("require m >= 2 and 1 <= b < m")
    if not __debug__:
        parser.error("run without -O: verification uses assertions")
    cases = [tuple(args.case)] if args.case else [(m, b) for m in range(3, 7) for b in range(1, m)]
    path = Path(__file__).resolve().parent / "whole_atom_certificates.json.gz"
    certs = json.loads(gzip.decompress(path.read_bytes())) if path.exists() else {}
    print("Whole-atom SAT + checked RUP / exact rational divisible witness", flush=True)
    print(f"continuum fiber lemma: VERIFIED {verify_local()} ordered local type/opponent/lie triples", flush=True)
    if not args.case:
        check_repairs()
    table3 = {(a, d): tuple(omit3(a, d) >> j & 1 for j in range(3))
              for a, d in product(types(3), repeat=2)}
    print(f"three-label omission table: VERIFIED ratio={verify(3, 2, table3)}", flush=True)
    for m, b in cases:
        for mode, solve in (("integral", lambda m, b: integral(m, b, certs, args.regenerate_certificates)),
                            ("divisible", divisible_witness),
                            ("lp", lambda m, b: linear_solver(m, b, args.timeout_ms))):
            if args.mode != mode and not (args.mode == "both" and mode != "lp"):
                continue
            label, table = solve(m, b)
            result = f"{mode} m={m} b={b}: {label}"
            if table is not None:
                result += f" VERIFIED ratio={verify(m, b, table)}"
                if mode == "integral":
                    assert all(v in (0, 1) for x in table.values() for v in x)
            print(result, flush=True)
    if args.regenerate_certificates:
        path.write_bytes(gzip.compress(json.dumps(certs, sort_keys=True, separators=(",", ":")).encode(), mtime=0))


if __name__ == "__main__":
    main()
