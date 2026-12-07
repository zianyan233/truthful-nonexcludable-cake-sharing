#!/usr/bin/env python3
"""Reconstruct weighted ordered prefix CNFs and replay frozen proof additions."""
from bisect import bisect_right
from fractions import Fraction
from pathlib import Path
import argparse
import gzip
import hashlib
import json

ROOT = Path(__file__).resolve().parent / "omega_po_certs"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def model(weights, cap, symmetry=False, strict=False, one_sided=False, hit_two=True):
    """Three tiers, ordered roles; allow caps only on empty-ballot cells by default."""
    require(weights and all(type(x) is int and x > 0 for x in weights), 'positive integer weights required')
    require(0 < cap < sum(weights), 'cap must be between 0 and total weight')
    n, universe = 1 << len(weights), (1 << len(weights)) - 1
    w = [sum(x for j, x in enumerate(weights) if s >> j & 1) for s in range(n)]
    clauses, cells, v = [], {}, 0

    def var():
        nonlocal v
        v += 1
        return v

    for a in range(n):
        for b in range(n):
            c, u = a & b, a | b
            options = {}
            for s in range(n):
                if (s & c != c or s & u != s or
                        (a and not s & a) or (hit_two and b and not s & b)):
                    continue
                if not c and (strict or not b or (not one_sided and not a)) and w[s] > cap:
                    continue
                if strict and c:
                    exclusive = s ^ c
                    common_cost = (0 if exclusive & a and exclusive & b else
                                   min(weights[j] for j in range(len(weights)) if c >> j & 1))
                    if w[exclusive] + common_cost > cap:
                        continue
                options[s] = var()
            cells[a, b] = options
            ids = tuple(options.values())
            clauses.append(ids)
            # Sequential at-most-one.
            prev = 0
            for i, x in enumerate(ids):
                if prev:
                    clauses.append((-x, -prev))
                if i + 1 < len(ids):
                    nxt = var()
                    clauses.append((-x, nxt))
                    if prev:
                        clauses.append((-prev, nxt))
                    prev = nxt

    if symmetry:
        # Each output can be renamed jointly via a permutation within each
        # equal-width class. Sort membership pairs at (U,0) and (0,U).
        left, right = cells[universe, 0], cells[0, universe]
        classes = [[j for j, x in enumerate(weights) if x == wt]
                   for wt in sorted(set(weights))]
        for p, x in left.items():
            if any((p >> j & 1) < (p >> k & 1)
                   for group in classes for j, k in zip(group, group[1:])):
                clauses.append((-x,))
                continue
            for q, y in right.items():
                if any((p >> j & 1) == (p >> k & 1)
                       and (q >> j & 1) < (q >> k & 1)
                       for group in classes for j, k in zip(group, group[1:])):
                    clauses.append((-x, -y))

    for role in range(2):
        for b in range(n):
            row = [cells[a, b] if role == 0 else cells[b, a] for a in range(n)]
            possible = sorted(set().union(*row))
            menu = {s: var() for s in possible}
            for options in row:
                clauses.extend((-x, menu[s]) for s, x in options.items())
            for a, options in enumerate(row):
                if not options:
                    continue
                for truth_score in ([w[s & a] for s in range(n)], [-w[s & (universe ^ a)] for s in range(n)]):
                    low = min(truth_score[s] for s in options)
                    hi = max(truth_score[s] for s in possible)
                    values = sorted({truth_score[s] for s in possible if truth_score[s] > low})
                    levels = {d: var() for d in values}
                    for d, e in zip(values, values[1:]):
                        clauses.append((-levels[e], levels[d]))
                    for s in possible:
                        d = truth_score[s]
                        if d > low:
                            clauses.append((-menu[s], levels[d]))
                    for s, x in options.items():
                        d = truth_score[s]
                        if d < hi:
                            # Every option is in possible, so d is either low or a level.
                            clauses.append((-x, -levels[values[bisect_right(values, d)]]))
    return v, clauses, cells


def six_cuts(weights, cap, clauses, cells, one_sided):
    require(weights == [1]*7 and cap == 4, 'six-label restriction applies only at k=7 cap=4')
    n = 127
    for ballot in [n] + [n ^ (1 << j) for j in range(7)]:
        roles = ((ballot, 0),) if one_sided else ((ballot, 0), (0, ballot))
        for cell in roles:
            for mask, x in cells[cell].items():
                if mask.bit_count() < 4:
                    clauses.append((-x,))


def verify_table(weights, cap, table, strict=False, one_sided=False, hit_two=True):
    n = 1 << len(weights)
    w = [sum(x for j, x in enumerate(weights) if s >> j & 1) for s in range(n)]
    require(len(table) == n * n, 'table length')
    ratio = Fraction(1)
    for a in range(n):
        for b in range(n):
            s = table[n * a + b]
            require(type(s) is int and 0 <= s < n and a & b & s == a & b
                    and s & (a | b) == s, 'invalid outcome')
            require(not (not b or (not one_sided and not a)) or w[s] <= cap, 'single-agent cap')
            if strict:
                c = a & b
                min_cover = (0 if (s ^ c) & a and (s ^ c) & b else
                             min((weights[j] for j in range(len(weights)) if c >> j & 1), default=0))
                require(w[s ^ c] + min_cover <= cap, 'strict hitting K cap')
            for r in ((a, b) if hit_two else (a,)):
                if r:
                    require(s & r, 'hitting')
                    ratio = min(ratio, Fraction(w[s & r], w[r]))
            for r in range(n):
                for truth, dev in ((a, table[n*r+b]), (b, table[n*a+r])):
                    require(w[s & truth] >= w[dev & truth], 'I1')
                    require(w[s & ~truth] <= w[dev & ~truth], 'I2')
    return ratio


def verify_lrat(n, clauses, proof_path):
    """Replay positive RUP hints; no native checker or solver is used."""
    originals = len(clauses)
    learned = {}
    last = originals
    steps = 0
    with gzip.open(proof_path, 'rt', encoding='ascii') as stream:
        for line in stream:
            vals = list(map(int, line.split()))
            require(len(vals) >= 4 and vals[0] > last and vals[-1] == 0, 'bad LRAT line')
            idx = vals[0]
            split = vals.index(0, 1)
            clause = vals[1:split]
            hints = vals[split+1:-1]
            require(all(0 < abs(x) <= n for x in clause), 'out-of-bounds literal')
            assn = {-x for x in clause}
            require(not any(-x in assn for x in assn), 'tautological lemma not supported')
            require(hints, 'missing hints')
            for i, hint in enumerate(hints):
                require(0 < hint < idx, 'bad/non-RUP hint')
                c = clauses[hint-1] if hint <= originals else learned[hint]
                remaining = {x for x in c if -x not in assn}
                if not remaining:
                    require(i == len(hints)-1, 'extra hints after conflict')
                    break
                require(len(remaining) == 1 and remaining.isdisjoint(assn), 'non-unit hint')
                assn.update(remaining)
            else:
                raise ValueError('hints did not reach conflict')
            last = idx
            steps += 1
            if not clause:
                require(not stream.read().strip(), 'unexpected data after empty clause')
                return steps
            learned[idx] = clause
    raise ValueError(f'empty clause not derived in {proof_path.name}')


def interval_prefix_utility(order, target, left, right):
    # Exact arithmetics for a disjoint full union; order lists physical blocks.
    selected = Fraction(0)
    for x, y in order:
        take = min(target, y-x)
        selected += max(Fraction(0), min(y, x+take, right) - max(x, left))
        target -= take
    require(target == 0, 'test window did not spend the budget')
    return selected


def verify_non_grid():
    path = ROOT / 'window_counterprofiles.json'
    records = json.loads(path.read_text(encoding='utf-8'))
    require(len(records) == 2, 'missing window counterprofiles')
    for rec in records:
        alpha, lo, hi = map(Fraction, (rec['alpha'], *rec['agent2']))
        require(0 < alpha < 1 and 0 < lo < hi < 1, 'bad interval or budget')
        left_order = [(Fraction(0), Fraction(1))]
        if rec['right_too']:
            # Reflect coordinates for the right-to-left physical prefix.
            require(interval_prefix_utility(left_order, alpha, 1-hi, 1-lo) == 0,
                    'right prefix serves agent 2')
        require(interval_prefix_utility(left_order, alpha, lo, hi) == 0,
                'left prefix serves agent 2')
        print(f'Window counterprofile at alpha={alpha}: agent 2 gets 0'
              + (' in either orientation' if rec['right_too'] else ''), flush=True)


def verify_finite_control():
    # A fixed atom partition: expose each atom as an S-piece followed by
    # its complement. This is not an unrestricted positive witness.
    widths = tuple(Fraction(x, 10) for x in (1, 2, 3, 4))
    types = range(1, 1 << len(widths))
    for alpha in (Fraction(1, 3), Fraction(4, 7)):
        outcomes = {}
        for a in types:
            for b in types:
                c, u = a & b, a | b
                common, retained, rest = [], [], []
                for j, w in enumerate(widths):
                    if c >> j & 1:
                        common.append((j, w))
                    elif u >> j & 1:
                        retained.append((j, alpha*w))
                        rest.append((j, (1-alpha)*w))
                spent = Fraction(0)
                alloc = [Fraction(0)] * len(widths)
                for j, w in common + retained + rest:
                    take = min(alpha-spent, w)
                    spent += take
                    alloc[j] += take
                outcomes[a, b] = alloc
                require(spent == min(alpha, sum(w for j, w in enumerate(widths) if u >> j & 1)),
                        'finite control union take')
                require(sum(x for j, x in enumerate(alloc) if c >> j & 1) ==
                        min(alpha, sum(w for j, w in enumerate(widths) if c >> j & 1)),
                        'finite control common take')
        for a in types:
            for b in types:
                for i, truth in enumerate((a, b)):
                    utility = lambda xs: sum(x for j, x in enumerate(xs) if truth >> j & 1)
                    honest = utility(outcomes[a, b])
                    require(honest >= alpha*utility(widths), 'finite control fairness')
                    for lie in types:
                        dev = (lie, b) if i == 0 else (a, lie)
                        require(honest >= utility(outcomes[dev]), 'finite control DSIC')
        print(f'Finite control at alpha={alpha}: 225 PO profiles, 6750 DSIC comparisons', flush=True)


def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def search(args):
    # Optional regeneration, never imported by the default verification.
    from pysat.solvers import Solver
    w = list(map(int, args.search.split(',')))
    print('building', w, args.cap, args.symmetry, args.strict, flush=True)
    n, clauses, cells = model(w, args.cap, args.symmetry, args.strict, args.one_sided)
    if args.six_cuts:
        six_cuts(w, args.cap, clauses, cells, args.one_sided)
    print('CNF', n, len(clauses), flush=True)
    with Solver(name=args.solver, bootstrap_with=clauses, with_proof=True) as solver:
        if args.quick_cadical:
            solver.configure(dict(elim=0, probe=0, vivify=0, subsume=0,
                                  decompose=0, transred=0, ternary=0))
        if args.conflicts:
            solver.conf_budget(args.conflicts)
            result = solver.solve_limited()
        else:
            result = solver.solve()
        print('result', result, solver.accum_stats(), flush=True)
        if result is False:
            proof = solver.get_proof()
            with gzip.open(args.output, 'wt', encoding='ascii') as f:
                for line in proof:
                    f.write(line + '\n')
                if not proof or proof[-1].strip() != '0':
                    f.write('0\n')
            print('proof', len(proof), digest(Path(args.output)), flush=True)
        elif result is True:
            chosen = set(solver.get_model())
            table = [next(s for s, x in opts.items() if x in chosen)
                     for opts in cells.values()]
            print('local ratio', verify_table(w, args.cap, table, args.strict, args.one_sided))
            Path(args.output).write_text(json.dumps(table) + '\n', encoding='utf-8')


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--search')
    p.add_argument('--cap', type=int)
    p.add_argument('--symmetry', action='store_true')
    p.add_argument('--strict', action='store_true')
    p.add_argument('--one-sided', action='store_true')
    p.add_argument('--six-cuts', action='store_true')
    p.add_argument('--solver', default='cadical195')
    p.add_argument('--quick-cadical', action='store_true')
    p.add_argument('--conflicts', type=int)
    p.add_argument('--output')
    args = p.parse_args()
    if args.search:
        require(args.cap and args.output, '--search requires --cap and --output')
        search(args)
        return
    records = json.loads((ROOT/'certificates.json').read_text(encoding='utf-8'))
    require(records, 'no certificates')
    for rec in records:
        weights, cap = rec['weights'], rec['cap']
        proof = ROOT / rec['proof']
        require(digest(proof) == rec['sha256'], 'SHA-256 mismatch')
        n, clauses, _ = model(weights, cap, rec['symmetry'], rec['strict'], rec['one_sided'])
        require([n, len(clauses)] == rec['cnf'], 'CNF dimensions mismatch')
        steps = verify_lrat(n, clauses, proof)
        require(steps == rec['steps'], 'proof length mismatch')
        print(f'{weights} cap={cap}: UNSAT ({n} variables, {len(clauses)} clauses, {steps} RUP additions)', flush=True)
    verify_non_grid()
    verify_finite_control()


if __name__ == '__main__':
    main()
