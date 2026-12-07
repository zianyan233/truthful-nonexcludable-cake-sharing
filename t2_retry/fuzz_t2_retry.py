"""Exact attacks on public cake rules. Run with python3 -B fuzz_t2_retry.py."""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from random import Random

# Each atom has 32 equal ticks. Cuts of ordinary cake fall at atom boundaries.
# The last tick of each atom is a distinguished window. The continuum pool
# has another one tick of total mass in each atom, spread densely in its rest.
M = 24
TICKS = 32
FULL = (1 << M) - 1
EPS = Fraction(3, 4)
CAP = 3                       # whole atoms per common grant
R = Fraction(2 * M, TICKS * M)
RULES = ('global', 'regulated', 'residual', 'pivotal', 'thresholds', 'multiplicity', 'charged', 'buffered', 'bands', 'grid_control')


@lru_cache(maxsize=None)
def mass(atoms, windows=0):
    return Fraction(atoms * TICKS + windows, M * TICKS)


def utility(allocation, true):
    cake, gifts, *fragment = allocation
    ticks = (gifts & true & ~cake).bit_count()
    if fragment and fragment[0] & true:
        ticks += fragment[1]
    return mass((cake & true).bit_count(), ticks)


def prefix(mask, size):
    if mask.bit_count() <= size:
        return mask
    taken = 0
    for _ in range(size):
        bit = mask & -mask
        taken |= bit
        mask ^= bit
    return taken


def levels(profile):
    # ge[k] holds atoms with at least k reporters.
    ge = [FULL] + [0] * len(profile)
    for count, report in enumerate(profile, 1):
        for k in range(count, 0, -1):
            ge[k] |= ge[k-1] & report
    return ge


def buffered_scan(profile, ge):
    # Section 5 scan with C=M_2, k=K=3 atoms, reserve r=48 ticks and
    # saturation k+2r=6 atoms. A partial prefix of an M_2 atom needs no
    # geometric inversion since that entire atom is selected anyway.
    shared = ge[2]
    if shared.bit_count() >= 2*CAP:
        return prefix(shared, 2*CAP), 0
    reserve = 2*M
    k = CAP*TICKS
    overlap = (TICKS-2)*shared.bit_count()
    room = k-overlap
    whole, fragment, ticks = shared, 0, 0
    remaining = ge[1]
    while remaining and room > 0:
        bit = remaining & -remaining
        remaining ^= bit
        if shared & bit:
            room -= 2
        elif room >= TICKS:
            whole |= bit
            room -= TICKS
        else:
            fragment, ticks = bit, room
            room = 0
    gifts = 0
    # q=min(r/2,(k+r-m)_+/2); for this grid it is zero or >=1 tick.
    if k+reserve-overlap >= 2:
        for a in profile:
            available = a & ~whole
            gifts |= available & -available
    # The distinguished window sits at the RIGHT end of its atom. A
    # non-full exclusive prefix stops at an even tick <=30, leaving it intact.
    return whole, gifts, fragment, ticks


def dedicated_bands(profile):
    cake = 0
    n = len(profile)
    for i, a in enumerate(profile):
        band = segment(i*M//n, (i+1)*M//n)
        claimed = prefix(band & a, CAP)
        cake |= claimed | prefix(band & ~a, CAP-claimed.bit_count())
    return cake, 0


def allocations(profile):
    ge = levels(profile)
    shared = ge[2]
    common = prefix(shared, CAP)
    private = regulated = residual = pivotal = 0
    nested = 0
    for layer in ge[2:]:
        nested |= prefix(layer, CAP)
    for a in profile:
        solo = a & ~shared
        bit = solo & -solo
        private |= bit
        # q=(r-m)_+/2. r=48 ticks, m=30 ticks per overlap atom.
        # A nonzero quota here is always at least one whole tick.
        if (a & shared).bit_count() * (TICKS-2) <= 2*M-2:
            regulated |= bit
        rest = a & ~common
        residual |= rest & -rest
        if (a & shared & ~ge[3]).bit_count() * (TICKS-2) <= 2*M-2:
            pivotal |= rest & -rest
    ranked = 0
    for layer in reversed(ge[1:]):
        ranked |= prefix(layer & ~ranked, CAP - ranked.bit_count())
    # Descending exact multiplicity, charging each selected unit to ALL its
    # supporters. Stop allocating a point if any supporter lacks credit.
    charged = 0
    credit = [CAP] * len(profile)
    for k in range(len(profile), 0, -1):
        layer = ge[k] & ~(ge[k+1] if k < len(profile) else 0)
        for i, a in enumerate(profile):
            if credit[i] == 0:
                layer &= ~a
        while layer:
            bit = layer & -layer
            layer ^= bit
            charged |= bit
            for i, a in enumerate(profile):
                if bit & a:
                    credit[i] -= 1
                    if credit[i] == 0:
                        layer &= ~a
    return ((common, private), (common, regulated), (common, residual),
            (common, pivotal), (nested, private), (ranked, 0), (charged, 0),
            buffered_scan(profile, ge), dedicated_bands(profile), (0, ge[1]))


def segment(lo, hi):
    return ((1 << (hi-lo)) - 1) << lo


def draw(rng, n, mode):
    def bit():
        return 1 << rng.randrange(M)

    def any_mask():
        return rng.randrange(1, FULL+1)
    def interval():
        x, y = sorted(rng.sample(range(M+1), 2))
        return segment(x, y)
    if mode == 0:
        return [any_mask() for _ in range(n)]
    if mode == 1:
        return [interval() for _ in range(n)]
    if mode == 2:
        anchor = bit()
        return [any_mask() | anchor for _ in range(n)]
    if mode == 3:
        base = interval()
        return [base & any_mask() or base & -base for _ in range(n)]
    if mode == 4:
        return [bit() | bit() for _ in range(n)]
    if mode == 5:
        cells = [0] * n
        for j in range(M):
            for i in rng.sample(range(n), rng.choice((1, 2))):
                cells[i] |= 1 << j
        return [a or bit() for a in cells]
    if mode == 6:
        return [segment(i*M//n, (i+1)*M//n) & any_mask()
                or 1 << (i*M//n) for i in range(n)]
    return [interval() | interval() for _ in range(n)]


def deviation(rng, profile, i, mode):
    a = profile[i]
    other = 0
    for j, b in enumerate(profile):
        if i != j:
            other |= b
    fresh = rng.randrange(1, FULL+1)
    candidates = (fresh, a & fresh, a | fresh, a & ~(fresh & other),
                  a ^ fresh, a & ~prefix(a & other, CAP), 1 << rng.randrange(M))
    x = candidates[mode]
    if x and x != a:
        return x
    return FULL if a != FULL else FULL ^ 1


def encode(profile):
    return ','.join(f'{a:06x}' for a in profile)


def positive(out, reports):
    support = out[0] | out[1]
    if len(out) == 4 and out[3]:
        support |= out[2]
    return all(support & a for a in reports)


def fuzz(n, trials, seed):
    rng = Random(seed+n)
    counts = [Counter() for _ in RULES]
    first = [{} for _ in RULES]
    coverage = Counter()
    for t in range(trials):
        p = draw(rng, n, t % 8)
        i = rng.randrange(n)
        x = deviation(rng, p, i, (t//8) % 7)
        d = p.copy()
        d[i] = x
        ge = levels(p)
        coverage['triple'] += bool(ge[3])
        coverage['all'] += bool(ge[n])
        coverage['withdraw'] += not bool(x & ~p[i])
        coverage['expand'] += not bool(p[i] & ~x)
        coverage['mixed'] += bool(x & ~p[i]) and bool(p[i] & ~x)
        y, z = allocations(p), allocations(d)
        perm = None
        if t % 17 == 0:
            order = p.copy()
            rng.shuffle(order)
            perm = allocations(order)
            coverage['permutation'] += 1
        for j, name in enumerate(RULES):
            before, after = utility(y[j], p[i]), utility(z[j], p[i])
            failures = {
                'dsic': after > before,
                'positive': not (positive(y[j], p) and positive(z[j], d)),
                'budget': max(utility(y[j], FULL), utility(z[j], FULL)) >= EPS,
                'anonymous': perm is not None and perm[j] != y[j],
            }
            counts[j].update(failures)
            for key, failed in failures.items():
                if failed and key not in first[j]:
                    first[j][key] = (f't={t} profile={encode(p)} i={i} lie={x:06x} '
                                     f'out={encode(y[j])}/{encode(z[j])} u={before}->{after}')
    print(f'n={n} trials_per_rule={trials} coverage={dict(coverage)}')
    for name, c, witnesses in zip(RULES, counts, first):
        print(f'  {name} {dict(c)}')
        for key, witness in witnesses.items():
            print(f'    first_{key} {witness}')


# Profiles from a SAT core, replayed without a SAT solver or CNF.
CORE = [
    (1, 2, 4), (1, 2, 8), (1, 4, 11), (1, 4, 14), (1, 6, 14),
    (1, 7, 8), (1, 7, 11), (1, 8, 14), (1, 10, 14), (1, 12, 14),
    (2, 4, 11), (2, 4, 13), (2, 5, 13), (2, 7, 8), (2, 7, 11),
    (2, 8, 13), (2, 9, 13), (2, 12, 13), (4, 9, 11), (4, 10, 11),
    (5, 7, 8), (5, 7, 13), (6, 7, 8), (6, 7, 14), (9, 11, 13),
    (10, 11, 14), (12, 13, 14),
]


def check_obstruction():
    # Each edge is one possible unilateral change with fixed opponents.
    domains = {p: {y for y in range(1, 15) if all(y & a for a in p)}
               for p in CORE}
    edges = []
    for p in CORE:
        for i, a in enumerate(p):
            for b in range(1, 16):
                q = tuple(sorted(p[:i] + p[i+1:] + (b,)))
                if p < q and q in domains:
                    edges.append((p, q, a, b))

    trace = []
    def feasible(d):
        while True:
            removed = 0
            for p, q, a, b in edges:
                pairs = [(y, z) for y in d[p] for z in d[q]
                         if (a & y).bit_count() >= (a & z).bit_count()
                         and (b & z).bit_count() >= (b & y).bit_count()]
                if not pairs:
                    trace.append(f'contradiction {p}:{sorted(d[p])} {q}:{sorted(d[q])}')
                    return False
                left = {y for y, z in pairs}
                right = {z for y, z in pairs}
                removed += len(d[p]) + len(d[q]) - len(left) - len(right)
                d[p], d[q] = left, right
            if removed == 0:
                break
        undecided = [p for p in d if len(d[p]) > 1]
        if not undecided:
            return True
        p = min(undecided, key=lambda p: len(d[p]))
        trace.append(f'branch {p} on {sorted(d[p])}')
        return any(feasible({**d, p: {y}}) for y in sorted(d[p]))

    result = feasible(domains)
    print(f'indivisible m=4 n=3 cap=3 profiles_in_certificate={len(CORE)} '
          f'edges={len(edges)} feasible={result}')
    print(*trace, sep='\n  ')
    assert not result


def witnesses():
    l = segment(0, CAP)
    r = segment(CAP, 2*CAP)
    d = 1 << (2*CAP)
    for n in (3, 4, 5):
        cases = [
            ('global', [l|r, l|r] + [d]*(n-2), l),
            ('regulated', [l|d] + [l]*(n-1), d),
            ('residual', [l|r]*n, (l|r) ^ (1 << CAP)),
            ('pivotal', [l|r]*n, (l|r) ^ (1 << CAP)),
            ('thresholds', [l|r]*n, r),
            ('charged', [l|r, r] + [l]*(n-2), r),
        ]
        for name, p, x in cases:
            j = RULES.index(name)
            u = utility(allocations(p)[j], p[0])
            v = utility(allocations([x]+p[1:])[j], p[0])
            print(f'witness n={n} {name} profile={encode(p)} i=0 lie={x:06x} u={u}->{v}')
            assert v > u
        p = [r, l|r] + [l]*(n-2)
        outcomes = allocations(p)
        for name, out in zip(RULES, outcomes):
            u = utility(out, p[0])
            print(f'shared_suffix n={n} {name} true_payoff={u}')
            if name not in ('bands', 'buffered'):
                assert (u > 0) == (name in ('residual', 'grid_control'))


def finite_games():
    # With three atoms and three voters, find all feasible indivisible
    # outputs for the three singletons. Also verify a divisible certificate
    # on every type, profile, and deviation of the four-atom, n=3 game.
    for m in (3, 4):
        singletons = [1 << j for j in range(3)]
        valid = [s for s in range(1 << m) if s.bit_count() <= 2
                 and all(s & a for a in singletons)]
        print(f'indivisible m={m} n=3 cap=2 singleton_profile feasible={valid}')
    m = 4
    types = range(1, 1 << m)
    def cuttable(p):
        union = 0
        for a in p:
            union |= a
        return union  # leftmost 1/32 of the cake in each claimed atom
    profiles = checks = 0
    for p in product(types, repeat=3):
        y = cuttable(p)
        assert Fraction(y.bit_count(), 32) < EPS and all(y & a for a in p)
        assert cuttable(tuple(reversed(p))) == y
        profiles += 1
        for i, true in enumerate(p):
            u = Fraction((true & y).bit_count(), 32)
            for x in types:
                z = cuttable(p[:i] + (x,) + p[i+1:])
                assert Fraction((true & z).bit_count(), 32) <= u
                checks += 1
    print(f'cuttable m=4 n=3 eps={EPS} profiles={profiles} dsic_checks={checks} violations=0')


def sat_search(m, n, cap):
    """Optional independent full-domain SAT search. Requires python-sat."""
    from pysat.solvers import Solver
    ids = {}

    def variable(key):
        if key not in ids:
            ids[key] = len(ids)+1
        return ids[key]

    types = range(1, 1 << m)
    outcomes = [y for y in types if y.bit_count() <= cap]
    menus = defaultdict(dict)
    rows = {}
    with Solver(name='cadical195') as solver:
        for p in combinations_with_replacement(types, n):
            row = [(y, variable((p, y))) for y in outcomes if all(y & a for a in p)]
            rows[p] = row
            solver.add_clause([v for _, v in row])
            for (_, v), (_, w) in combinations(row, 2):
                solver.add_clause([-v, -w])
            for a in set(p):
                others = list(p)
                others.remove(a)
                menus[tuple(others)][a] = row

        # If some different report can reach utility h for a, the truthful
        # row must itself choose an outcome giving a utility at least h.
        for others, choices in menus.items():
            for a, row in choices.items():
                for h in range(1, min(a.bit_count(), cap)+1):
                    flag = variable((others, a, h))
                    solver.add_clause([-flag] + [w for y, w in row if (a & y).bit_count() >= h])
                    for b, other_row in choices.items():
                        if a != b:
                            for y, w in other_row:
                                if (a & y).bit_count() >= h:
                                    solver.add_clause([flag, -w])
        exists = solver.solve()
        if exists:
            model = set(solver.get_model())
            rule = {p: next(y for y, v in row if v in model) for p, row in rows.items()}
            for p, y in rule.items():
                assert y.bit_count() <= cap and all(y & a for a in p)
                for i, a in enumerate(p):
                    for b in types:
                        q = tuple(sorted(p[:i] + (b,) + p[i+1:]))
                        assert (y & a).bit_count() >= (rule[q] & a).bit_count()
        print(f'full_SAT m={m} n={n} cap={cap} profiles={len(rows)} feasible={exists}')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--per-n', type=int, default=100_000)
    parser.add_argument('--seed', type=int, default=386375)
    parser.add_argument('--sat', action='store_true', help='also run the full-domain SAT searches')
    args = parser.parse_args()
    print(f'seed={args.seed} atoms={M} ticks_per_atom={TICKS} eps={EPS} cap={mass(CAP)} r={R}')
    for count in (3, 4, 5):
        fuzz(count, args.per_n, args.seed)
    witnesses()
    finite_games()
    check_obstruction()
    if args.sat:
        for game in ((3, 2, 2), (4, 2, 2), (4, 2, 3), (4, 3, 3), (5, 3, 4)):
            sat_search(*game)
