#!/usr/bin/env python3
"""Independent exact checks. Run python3 -I -S -B verify_po_trapping.py."""
from bisect import bisect_right
from fractions import Fraction as F
from itertools import accumulate
from pathlib import Path
from random import Random
import gzip
import json
from runpy import run_path

ROOT = Path(__file__).resolve().parent
CASES = [(tuple([1] * k), c) for k, c in
         [(3, 1), (4, 2), (5, 2), (5, 3), (6, 3), (6, 4), (7, 4),
          (4, 3), (5, 4), (6, 5)]]
CASES += [((2, 2, 1, 1), 3), ((2, 2, 2, 1, 1), 4),
          ((3, 2, 2, 1, 1), 4), ((3, 2, 2, 1, 1), 5)]


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def name(w, c):
    return ''.join(map(str, w)) + '_' + str(c)


def bits(m):
    while m:
        low = m & -m
        yield low.bit_length() - 1
        m ^= low


def mask_weights(w):
    return [sum(w[j] for j in bits(s)) for s in range(1 << len(w))]


def whole_cnf(w, c):
    """Whole-fiber PO, positivity and DSIC; only legal nonempty reports."""
    mass = mask_weights(w)
    n = len(mass)
    outcomes = [s for s in range(n) if mass[s] <= c]
    clauses, cells, count = [], {}, 0

    def var():
        nonlocal count
        count += 1
        return count

    for a in range(1, n):
        for b in range(1, n):
            scores = {s: (mass[s & a], mass[s & b]) for s in outcomes}
            po = set()
            best = -1
            # A (strictly lower first, equal second) pair is still dominated.
            for u, v in sorted(set(scores.values()), reverse=True):
                if v > best:
                    po.add((u, v))
                    best = v
            options = cells[a, b] = {s: var() for s, pair in scores.items()
                                      if min(pair) > 0 and pair in po}
            vals = tuple(options.values())
            clauses.append(vals)
            prev = 0
            for i, x in enumerate(vals):
                if prev:
                    clauses.append((-x, -prev))
                if i + 1 < len(vals):
                    p = var()
                    clauses.append((-x, p))
                    if prev:
                        clauses.append((-prev, p))
                    prev = p

    # The empty option clause already gives an independent root refutation.
    if () in clauses:
        return count, clauses, cells
    for role in range(2):
        for b in range(1, n):
            row = [cells[a, b] if role == 0 else cells[b, a] for a in range(1, n)]
            poss = sorted(set().union(*row))
            menu = {s: var() for s in poss}
            clauses.extend((-x, menu[s]) for opt in row for s, x in opt.items())
            for a, opt in enumerate(row, 1):
                vals = {s: mass[s & a] for s in poss}
                low = min(vals[s] for s in opt)
                above = sorted({v for v in vals.values() if v > low})
                levels = {v: var() for v in above}
                clauses.extend((-levels[v], levels[u]) for u, v in zip(above, above[1:]))
                clauses.extend((-menu[s], levels[v]) for s, v in vals.items() if v > low)
                for s, x in opt.items():
                    i = bisect_right(above, vals[s])
                    if i < len(above):
                        clauses.append((-x, -levels[above[i]]))
    return count, clauses, cells


def verify_lrat(n, clauses, path):
    """Replay textual positive-hint LRAT, with optional deletions."""
    original_count = len(clauses)
    cs = dict(enumerate(clauses, 1))
    last = steps = 0
    terminal = False
    assigned = [0] * (2*n+1)
    with gzip.open(path, 'rt', encoding='ascii') as f:
        for line in f:
            p = line.split()
            if not p or p[0] == 'c':
                continue
            idx = int(p[0])
            if p[1] == 'd':
                require(p[-1] == '0' and idx >= last, 'bad deletion')
                for h in map(int, p[2:-1]):
                    cs.pop(h, None)
                continue
            require(not terminal and idx > max(last, original_count) and p[-1] == '0',
                    'bad LRAT addition')
            split = p.index('0', 1)
            clause = tuple(map(int, p[1:split]))
            require(all(0 < abs(l) <= n for l in clause), 'bad LRAT literal')
            hints = tuple(map(int, p[split+1:-1]))
            require(hints, 'empty hint chain')
            for l in clause:
                require(assigned[l] != idx, 'tautological lemma')
                assigned[-l] = idx
            for i, h in enumerate(hints):
                require(0 < h < idx and h in cs, f'unsupported LRAT hint {h}')
                unassigned = 0
                for l in cs[h]:
                    if assigned[-l] != idx:
                        if assigned[l] == idx or (unassigned and l != unassigned):
                            raise ValueError('non-unit/satisfied hint')
                        unassigned = l
                if not unassigned:
                    require(i + 1 == len(hints), 'data after conflict')
                    break
                assigned[unassigned] = idx
            else:
                raise ValueError('RUP failed')
            cs[idx] = clause
            steps += 1
            last = idx
            terminal = not clause
    require(terminal, 'no empty clause derived')
    return steps


def verify_whole(w, c, table):
    mass = mask_weights(w)
    legal = [s for s, t in enumerate(mass) if t <= c]
    n = len(mass) - 1
    require(len(table) == n*n, 'whole table length')
    ratio = F(1)
    for a in range(1, n+1):
        for b in range(1, n+1):
            s = table[(a-1)*n+b-1]
            require(s in legal, 'whole budget')
            x, y = mass[a & s], mass[b & s]
            require(min(x, y) > 0, 'whole positivity')
            require(not any(mass[a&t] >= x and mass[b&t] >= y
                            and mass[a&t]+mass[b&t] > x+y for t in legal), 'whole PO')
            ratio = min(ratio, F(x, mass[a]), F(y, mass[b]))
            for t in range(n):
                require(mass[a & table[t*n+b-1]] <= x, 'whole DSIC A')
                require(mass[b & table[(a-1)*n+t]] <= y, 'whole DSIC B')
    return ratio


def divisible_seed(w, c):
    """Integer coordinates in units 1/W²; seed = common, fixed S, rest."""
    W = sum(w)
    n = (1 << len(w)) - 1
    for a in range(1, n+1):
        for b in range(1, n+1):
            y = [0] * len(w)
            left = c * W
            for mask, mult in ((a & b, W), (a ^ b, c), (a ^ b, W-c)):
                for j in bits(mask):
                    add = min(left, mult*w[j])
                    y[j] += add
                    left -= add
            yield y


def verify_divisible(w, c, table):
    W = sum(w)
    widths = tuple(v * W for v in w)
    cap = c * W
    masks = [tuple(bits(a)) for a in range(1, 1 << len(w))]
    n = len(masks)
    require(len(table) == n*n, 'divisible table length')
    scores = [[0] * n for _ in table]
    ratio = F(1)
    # Scores are integer multiples of 1/W². No floating point rounding.
    for a in range(n):
        for b in range(n):
            k = a*n+b
            y = table[k]
            require(len(y) == len(w) and all(type(t) is int and 0 <= t <= v
                                            for t, v in zip(y, widths)), 'box')
            union, common = (a+1) | (b+1), (a+1) & (b+1)
            require(sum(y[j] for j in bits(union)) ==
                    min(cap, sum(widths[j] for j in bits(union))) == sum(y), 'union PO')
            require(sum(y[j] for j in bits(common)) ==
                    min(cap, sum(widths[j] for j in bits(common))), 'common PO')
            for i, jj in enumerate(masks):
                scores[k][i] = sum(y[j] for j in jj)
            for i in (a, b):
                ratio = min(ratio, F(scores[k][i], sum(widths[j] for j in masks[i])))
    for a in range(n):
        for b in range(n):
            k = a*n+b
            for r in range(n):
                require(scores[k][a] >= scores[r*n+b][a], 'divisible DSIC A')
                require(scores[k][b] >= scores[a*n+r][b], 'divisible DSIC B')
    require(ratio > 0, 'divisible positivity')
    return ratio


def interval_scan(A, B, S, cap, cuts=None):
    """Return interval pieces, using a common exact endpoint refinement."""
    if cuts is None:
        cuts = sorted({F(0), F(1)} | {x for D in (A, B, S) for p in D for x in p})
    tiers = [[], [], []]
    for lo, hi in zip(cuts, cuts[1:]):
        a, b, s = [any(l <= lo < r for l, r in D) for D in (A, B, S)]
        if a or b:
            tiers[0 if a and b else 1 if s else 2].append((lo, hi))
    y = []
    for tier in tiers:
        for lo, hi in tier:
            p = min(cap, hi-lo)
            if p:
                y.append((lo, lo+p))
                cap -= p
            if not cap:
                return y
    return y


def measure(A):
    return sum((r-l for l, r in A), F(0))


def utility(A, Y):
    return sum((max(F(0), min(r, v)-max(l, u)) for l, r in A for u, v in Y
                if l < v and u < r), F(0))


def interval_checks(A, B, R, T, S, e):
    """Exact independent endpoint sweep for the large off-grid sample."""
    events = {F(0):0, F(1):0}
    for j,D in enumerate((A,B,R,T,S)):
        for lo,hi in D:
            events[lo] = events.get(lo,0) ^ (1 << j)
            events[hi] = events.get(hi,0) ^ (1 << j)
    points = sorted(events)
    m = 0
    tiers = [[[],[],[]] for _ in range(3)]
    common = union = F(0)
    for lo,hi in zip(points,points[1:]):
        m ^= events[lo]
        a,b,r,t,favored = ((m>>j)&1 for j in range(5))
        length = hi-lo
        if a or b:
            union += length
            if a and b:
                common += length
        for i,(r1,r2) in enumerate(((a,b),(r,b),(a,t))):
            if r1 or r2:
                tiers[i][0 if r1 and r2 else 1 if favored else 2].append((length,a,b))
    totals = []
    for deck in tiers:
        left = e
        x = y = F(0)
        for tier in deck:
            for length,a,b in tier:
                p = min(length,left)
                if a:
                    x += p
                if b:
                    y += p
                left -= p
                if not left:
                    break
            if not left:
                break
        totals.append((x,y,e-left))
    x,y,spent = totals[0]
    require(spent == min(e,union) and x+y == min(e,union)+min(e,common), 'interval PO')
    require(x >= totals[1][0] and y >= totals[2][1], 'interval DSIC')


def check_interval_lifts():
    # Explicit DSIC/PO lift of each seed table, not of arbitrary CDCL models.
    for w, c in CASES:
        W = sum(w)
        cut = [F(0)] + list(accumulate(F(x, W) for x in w))
        atoms = list(zip(cut, cut[1:]))
        e = F(c, W)
        S = [(l, l+(r-l)*e) for l, r in atoms]
        table = divisible_seed(w, c)
        n = (1 << len(w))-1
        # Keep exact checks on these original interval unions, including every
        # cell at k<=5 and a deterministic diagonal/superdiagonal at larger k.
        for a in range(1, n+1):
            A = [atoms[j] for j in bits(a)]
            for b in range(1, n+1):
                v = next(table)
                if len(w) > 5 and b not in (a, 1+a % n):
                    continue
                B = [atoms[j] for j in bits(b)]
                y = interval_scan(A, B, S, e)
                require([utility([p], y)*W*W for p in atoms] == v, 'seed lift')
        # Opponent covers S, other type is disjoint from S: exactly zero.
        outside = [(v, r) for (_, v), (_, r) in zip(S, atoms)]
        y = interval_scan(outside, S, S, e)
        require(measure(S) == e and measure(outside) == 1-e and
                utility(outside, y) == 0 and utility(S, y) == e, 'zero-share witness')
        print(f'interval lift {name(w,c)}: exact global counterprofile, '
              f'ratio=0 (outcome utilities 0,{e})')

    # Off the original partition: independent rational endpoints and lies,
    # including cases where the true and lie endpoints differ.
    rng = Random(2102)

    def ballot():
        q = rng.choice([17, 19, 23, 29, 31, 37, 41])
        k = rng.choice([2, 2, 4])
        p = sorted(rng.sample(range(q+1), k))
        return [(F(l,q), F(r,q)) for l,r in zip(p[::2], p[1::2])]

    configs = [(F(1,3), [F(1,3)]*3), (F(2,5), [F(2,5),F(1,5),F(2,5)]),
               (F(1,2), [F(1,4)]*4), (F(3,5), [F(1,5)]*5),
               (F(4,7), [F(1,7)]*7), (F(5,8), [F(3,8),F(1,8),F(4,8)])]
    total = 0
    for e, widths in configs:
        cuts = [F(0)] + list(accumulate(widths))
        S = [(l, l+(r-l)*e) for l,r in zip(cuts, cuts[1:])]
        for _ in range(17000):
            A,B,R,T = ballot(),ballot(),ballot(),ballot()
            interval_checks(A,B,R,T,S,e)
            total += 1
    print(f'Fraction interval checks: {total} profiles, {total*2} deviations checked')


def check_lift_obstructions():
    for w,c in CASES:
        W = sum(w)
        e = F(c,W)
        # A=B consists of the left half of every fiber. The naive lift
        # scales a full/full fiber-union outcome by 1/2 and stops.
        cuts = [F(0)] + list(accumulate(F(x,W) for x in w))
        A = [(l,(l+r)/2) for l,r in zip(cuts,cuts[1:])]
        naive = [(l,l+e*(r-l)) for l,r in A]
        better = interval_scan(A,A,[],e)
        require(utility(A,naive) == e/2 < utility(A,better) == min(e,F(1,2)),
                'slab scaling obstruction')

        # Uniform density utility cannot be purified to the same profile
        # utilities by an indicator-valued DSIC rule.
        a, h = F(1,2), e/4
        x = e*a
        exclusive_after_uniform = a*(e-h)/(1-h)
        require(0 < h <= e*(1-a) and
                x-exclusive_after_uniform == a*h*(1-e)/(1-h) > 0,
                'adaptive non-purification gap')
    print('Lift obstructions: exact slab-PO and uniform-utility-trap gaps')


def load(path):
    with gzip.open(path,'rt',encoding='ascii') as f:
        return json.load(f)


def main():
    cert = ROOT/'final_po_certs'
    sat = {'1111_3','11111_4','111111_4','111111_5'}
    for w,c in CASES:
        tag = name(w,c)
        v, clauses, _ = whole_cnf(w,c)
        if tag in sat:
            whole = verify_whole(w,c,load(cert/(tag+'.whole.json.gz')))
            print(f'{tag} whole SAT ratio={whole} vars={v} clauses={len(clauses)}',flush=True)
        else:
            steps = verify_lrat(v,clauses,cert/(tag+'.whole.lrat.gz'))
            print(f'{tag} whole UNSAT vars={v} clauses={len(clauses)} RUP={steps}',flush=True)
        del clauses, _
        table = load(cert/(tag+'.divisible.json.gz'))
        ratio = verify_divisible(w,c,table)
        seed = list(divisible_seed(w,c))
        if table != seed:
            require(verify_divisible(w,c,seed) == F(c,sum(w)), 'sharp divisible seed')
        else:
            require(ratio == F(c,sum(w)), 'sharp divisible seed')
        print(f'{tag} divisible SAT CDCL ratio={ratio}, explicit seed ratio={F(c,sum(w))}',
              flush=True)

    lp = run_path(str(cert/'adaptive_lp.py'))
    cases, certs = list(lp['cases']()), load(cert/'adaptive.json.gz')
    require(len(cases) == len(certs), 'adaptive case count')
    for case,data in zip(cases,certs):
        gamma,n,rows,support = lp['check'](case,data)
        require(gamma == case[0], 'unexpected one-anchor optimum')
        print('adaptive', *(str(x) for x in case),
              f'gamma={gamma}, vars={n} inequalities={rows} dual_support={support}',flush=True)

    check_lift_obstructions()
    check_interval_lifts()
    print('PASS: all whole-fiber, divisible-fiber, adaptive LP, and interval checks')


if __name__ == '__main__':
    main()
