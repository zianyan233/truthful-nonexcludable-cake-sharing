#!/usr/bin/env python3
"""Exact finite-fiber search and independent verification of frozen witnesses."""
import argparse
import json
from fractions import Fraction
from itertools import product
from pathlib import Path


CASES = [(3, 1), (4, 2), (5, 2), (5, 3), (6, 2), (6, 3), (3, 2)]
WITNESSES = Path(__file__).resolve().parent / "kfiber_witnesses.json"


def solve(k, cap, anonymous, exact=False, nonempty_ballots=False,
          weights=None, conflicts=None, backend="g4", min_ratio=None):
    from pysat.solvers import Solver

    weight = [0] * (1 << k)
    weights = weights or [1] * k
    for mask in range(1, 1 << k):
        bit = mask & -mask
        weight[mask] = weight[mask ^ bit] + weights[bit.bit_length() - 1]
    ballots = range(int(nonempty_ballots), 1 << k)
    outcomes = [
        s for s in range(1 << k)
        if (weight[s] == cap if exact else weight[s] <= cap)
    ]
    last = 0

    def fresh():
        nonlocal last
        last += 1
        return last

    def key(a, b):
        return (min(a, b), max(a, b)) if anonymous else (a, b)

    with Solver(name=backend) as sat:
        cells = {}
        for a in ballots:
            for b in ballots:
                p = key(a, b)
                if p not in cells:
                    options = {
                        s: fresh() for s in outcomes
                        if (not a or a & s) and (not b or b & s)
                        and (min_ratio is None or (
                            weight[a & s] >= min_ratio * weight[a]
                            and weight[b & s] >= min_ratio * weight[b]
                        ))
                    }
                    cells[p] = options
                    sat.add_clause(list(options.values()))
                    # A sequential at-most-one encoding.
                    prefix = None
                    for x in options.values():
                        nxt = fresh()
                        sat.add_clause([-x, nxt])
                        if prefix is not None:
                            sat.add_clause([-prefix, nxt])
                            sat.add_clause([-x, -prefix])
                        prefix = nxt
        for agent in range(1 if anonymous else 2):
            for fixed in ballots:
                row = {
                    a: cells[key(a, fixed) if agent == 0 else key(fixed, a)]
                    for a in ballots
                }
                menu = {s: fresh() for s in outcomes}
                for options in row.values():
                    for s, v in options.items():
                        sat.add_clause([-v, menu[s]])
                for a, options in row.items():
                    vals = [weight[a & s] for s in options]
                    if not vals:
                        continue
                    for score in range(min(vals) + 1, max(
                        weight[a & s] for s in outcomes
                    ) + 1):
                        available = fresh()
                        for s in outcomes:
                            if weight[a & s] >= score:
                                sat.add_clause([-menu[s], available])
                        for s, v in options.items():
                            if weight[a & s] < score:
                                sat.add_clause([-v, -available])
        if conflicts is None:
            result = sat.solve()
        else:
            sat.conf_budget(conflicts)
            result = sat.solve_limited()
        if result is None:
            return "UNKNOWN"
        if not result:
            return None
        model = {v for v in sat.get_model() if v > 0}
        return {
            (a, b): next(s for s, v in cells[key(a, b)].items() if v in model)
            for a in ballots for b in ballots
        }


def verify(k, cap, table, anonymous, exact=False, nonempty_ballots=False,
           weights=None):
    """Independent direct set-based check; does not use SAT constraints."""
    ballots = range(int(nonempty_ballots), 1 << k)
    assert set(table) == {(a, b) for a in ballots for b in ballots}

    def labels(mask):
        assert 0 <= mask < 1 << k
        return {i for i in range(k) if mask & (1 << i)}

    weights = weights or [1] * k
    sets = {mask: labels(mask) for mask in range(1 << k)}

    def score(xs):
        return sum(weights[i] for i in xs)
    ratios = []
    comparisons = 0
    for (a, b), s in table.items():
        chosen = sets[s]
        assert score(chosen) == cap if exact else score(chosen) <= cap
        if anonymous:
            assert table[b, a] == s
        for own, swap in [(a, lambda d: (d, b)), (b, lambda d: (a, d))]:
            true = sets[own]
            u = score(chosen & true)
            if true:
                assert u > 0
                ratios.append(Fraction(u, score(true)))
            for d in ballots:
                assert u >= score(true & sets[table[swap(d)]]), ((a, b), d)
                comparisons += 1
    return min(ratios), comparisons


# The cap-two proof in report.md, in exactly the same order.
# Each line is: candidate profile, excluded outcome, supporting profile.
CERT = """
3 5 3 3 12
5 12 12 3 12
2 5 3 3 5
5 8 12 5 12
5 10 12 5 12
6 5 5 2 5
14 5 5 2 5
6 1 5 6 5
14 1 5 14 5
5 9 5 5 8
5 11 5 5 8
4 9 5 5 9
4 11 5 5 11
6 3 6 6 1
6 11 6 6 1
4 3 6 6 3
12 3 6 6 3
14 3 6 6 3
4 11 6 6 11
12 9 9 4 9
14 9 9 4 9
12 3 9 12 9
12 11 9 12 9
12 11 10 4 11
12 2 10 12 11
12 3 10 12 11
5 3 3 4 3
5 10 3 5 3
12 5 12 12 3
14 1 9 14 9
8 5 12 12 5
12 6 12 12 2
8 6 12 12 6
14 3 10 14 1
8 3 10 14 3
9 5 5 8 5
11 5 5 8 5
9 4 5 9 5
11 4 5 11 5
11 6 6 8 6
11 4 6 11 6
9 3 3 8 3
9 2 3 9 3
9 12 9 9 4
11 12 9 9 12
11 12 10 11 4
2 12 10 11 12
9 10 9 9 2
5 10 9 9 10
6 12 12 2 12
6 8 12 6 12
6 10 12 6 12
6 10 2 5 10
6 10 3 5 10
6 10 10 5 10
6 10 6 6 8
"""


def verify_obstructions():
    subsets = {x: {i for i in range(4) if x & (1 << i)} for x in range(1, 16)}
    domains = {
        (a, b): {x for x, s in subsets.items()
                 if len(s) <= 2 and s & subsets[a] and s & subsets[b]}
        for a, b in product(range(1, 15), repeat=2)
    }
    assert domains[3, 12] == {5, 6, 9, 10}
    # The swaps 1<->2 and 4<->8 (singleton bit values) send 5 to each option.
    assert {x | y for x in (1, 2) for y in (4, 8)} == domains[3, 12]
    domains[3, 12] = {5}
    steps = CERT.strip().splitlines()
    for line in steps:
        a, b, x, c, d = map(int, line.split())
        p, q = (a, b), (c, d)
        assert (a == c) != (b == d) and x in domains[p] and domains[q]
        idx = int(a == c)

        def payoff(t, s):
            return len(subsets[t] & subsets[s])

        assert all(payoff(p[idx], x) < payoff(p[idx], y)
                   or payoff(q[idx], y) < payoff(q[idx], x)
                   for y in domains[q]), (p, x, q)
        domains[p].remove(x)
    assert not domains[6, 10]
    # Disjoint singleton approvals cannot share a size-one outcome.
    assert not any(x & 1 and x & 2 for x in (0, 1, 2, 4))
    # Cross-check the weighted singleton obstruction on small integer widths.
    for k in (2, 3, 4):
        for weights in product(range(1, 5), repeat=k):
            i, j = sorted(range(k), key=weights.__getitem__, reverse=True)[:2]
            forced_cost = weights[i] + weights[j]
            candidates = [sum(weights[l] for l in range(k) if s & (1 << l))
                          for s in range(1 << k) if s & (1 << i) and s & (1 << j)]
            assert min(candidates) == forced_cost
            assert Fraction(forced_cost, sum(weights)) >= Fraction(2, k)
    return len(steps)


def three_fiber(a, b):
    s, t = 7 ^ a, 7 ^ b
    if s & t:
        omit = (s & t) & -(s & t)
    elif not (s and t):
        omit = ((s | t) & -(s | t)) or 1
    else:
        if t.bit_count() < s.bit_count():
            s, t = t, s
        beats_s = 1 << (s.bit_length() % 3)
        omit = beats_s if beats_s & t else s
    return 7 ^ omit


def nested(a, b):
    a = [(a >> (3 * i)) & 7 for i in range(3)]
    b = [(b >> (3 * i)) & 7 for i in range(3)]
    outer = three_fiber(sum(1 << i for i, x in enumerate(a) if x),
                        sum(1 << i for i, x in enumerate(b) if x))
    return sum(three_fiber(a[i], b[i]) << (3 * i)
               for i in range(3) if outer & (1 << i))


def verify_nested_counterexample():
    a, b, dev = 11, 64, 3
    x, y = nested(a, b), nested(dev, b)
    before, after = (a & x).bit_count(), (a & y).bit_count()
    assert (x, y, before, after) == (360, 323, 1, 2)
    assert x.bit_count() == y.bit_count() == 4
    return a, b, dev, x, y, Fraction(before, 9), Fraction(after, 9)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", nargs="*", help="case(s) in k,cap form")
    parser.add_argument("--exact", action="store_true", help="require exact spending")
    parser.add_argument("--nonempty-ballots", action="store_true")
    parser.add_argument("--weights", help="one case only; comma-separated positive integers")
    parser.add_argument("--conflicts", type=int, help="optional solver conflict budget")
    parser.add_argument("--backend", default="g4")
    parser.add_argument("--min-ratio", type=Fraction, help="require a rational normalized share")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--verify-only", action="store_true", help="no SAT dependency")
    mode.add_argument("--write-witnesses", action="store_true", help="freeze default SAT solutions")
    args = parser.parse_args()
    cases = [tuple(map(int, s.split(","))) for s in args.case] or CASES
    weights = [int(x) for x in args.weights.split(",")] if args.weights else None
    is_default = not (args.case or args.exact or args.nonempty_ballots or args.weights
                      or args.conflicts is not None or args.backend != "g4" or args.min_ratio is not None)
    if (args.verify_only or args.write_witnesses) and not is_default:
        parser.error("witness read/write modes require the default batch")
    if weights and (len(cases) != 1 or cases[0][0] != len(weights) or min(weights) <= 0):
        parser.error("provide one positive weight per label in exactly one case")
    if args.min_ratio is not None and not (0 < args.min_ratio <= 1):
        parser.error("--min-ratio must be in (0,1]")
    if args.conflicts is not None and args.conflicts < 1:
        parser.error("--conflicts must be positive")
    if is_default and not args.write_witnesses:
        frozen = json.loads(WITNESSES.read_text())
    else:
        frozen = {}
    if is_default:
        print(f"Obstruction certificate: {verify_obstructions()} eliminations; PASS")
        a, b, d, x, y, old, new = verify_nested_counterexample()
        print(f"Nested counterexample: A={a} B={b} dev={d} outcomes={x}->{y} "
              f"utility={old}->{new}")
        historical = {(a, b): three_fiber(a, b) for a, b in product(range(8), repeat=2)}
        ratio, checks = verify(3, 2, historical, True, exact=True)
        print(f"Repository three-fiber rule: DSIC={checks} normalized={ratio}")
    for k, cap in cases:
        total = sum(weights) if weights else k
        if not (k >= 1 and 1 <= cap <= total):
            parser.error("positive k and 1 <= cap <= total weight required")
        for anonymous in (True, False):
            label = "anonymous" if anonymous else "unrestricted"
            tag = f"{k},{cap}:{label}"
            desc = f"k={k} m={cap} alpha={Fraction(cap, total)} {label}"
            start = int(args.nonempty_ballots)
            profiles = list(product(range(start, 1 << k), repeat=2))
            if args.verify_only:
                table = dict(zip(profiles, frozen[tag], strict=True)) if tag in frozen else None
            else:
                table = solve(k, cap, anonymous, args.exact, args.nonempty_ballots,
                              weights, args.conflicts, args.backend, args.min_ratio)
            certified_no = is_default and (cap == 1 or cap == 2 and k >= 4)
            if table == "UNKNOWN":
                print(f"{desc}: UNKNOWN (conflict limit)", flush=True)
            elif table is None:
                if is_default:
                    assert certified_no and tag not in frozen
                status = "UNSAT (certificate)" if certified_no else "UNSAT (solver)"
                print(f"{desc}: {status}", flush=True)
            else:
                assert not certified_no
                ratio, comparisons = verify(
                    k, cap, table, anonymous, args.exact, args.nonempty_ballots, weights
                )
                if args.min_ratio is not None:
                    assert ratio >= args.min_ratio
                if args.write_witnesses:
                    frozen[tag] = [table[p] for p in profiles]
                elif is_default:
                    saved = dict(zip(profiles, frozen[tag], strict=True))
                    saved_ratio, _ = verify(k, cap, saved, anonymous)
                    # Report the frozen mechanism; SAT may find another one.
                    ratio = saved_ratio
                print(f"{desc}: SAT; profiles={len(table)} DSIC={comparisons} "
                      f"normalized={ratio}", flush=True)
    if args.write_witnesses:
        with WITNESSES.open("x", encoding="utf-8") as f:
            f.write("{\n")
            f.write(",\n".join(f"  {json.dumps(k)}: {json.dumps(v)}" for k, v in frozen.items()))
            f.write("\n}\n")
    print("PASS")


if __name__ == "__main__":
    main()
