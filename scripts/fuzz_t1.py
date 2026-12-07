#!/usr/bin/env python3
"""Theorem T1 reference implementation and exact-Fraction adversarial harness."""
import argparse
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from random import Random

Z, ONE = F(0), F(1)
EMPTY = ()
CAKE = ((Z, ONE),)


def normalize(intervals):
    out = []
    for a, b in sorted(intervals):
        if a >= b:
            continue
        if out and a <= out[-1][1]:
            out[-1] = (out[-1][0], max(b, out[-1][1]))
        else:
            out.append((a, b))
    return tuple(out)


def length(s):
    return sum((b - a for a, b in s), Z)


def intersect(s, t):
    i = j = 0
    out = []
    while i < len(s) and j < len(t):
        a, b = s[i]
        c, d = t[j]
        l, r = max(a, c), min(b, d)
        if l < r:
            out.append((l, r))
        if b <= d:
            i += 1
        if d <= b:
            j += 1
    return tuple(out)


def subtract(s, t):
    """Difference in measure; close the positive-length pieces."""
    j = 0
    out = []
    for a, b in s:
        while j < len(t) and t[j][1] <= a:
            j += 1
        while j < len(t) and t[j][0] < b:
            c, d = t[j]
            if a < c:
                out.append((a, c))
            a = max(a, d)
            if a >= b:
                break
            j += 1
        if a < b:
            out.append((a, b))
    return tuple(out)


def clip(s, a, b):
    return tuple((max(a, l), min(b, r)) for l, r in s if l < b and a < r)


def prefix(s, cap):
    out = []
    for a, b in s:
        if cap <= 0:
            break
        x = min(b, a + cap)
        out.append((a, x))
        cap -= x - a
    return tuple(out)


def ceil_log_inv(x):
    """Least k >= 0 with 2^-k <= x (0 < x <= 1)."""
    k = max(0, x.denominator.bit_length() - x.numerator.bit_length())
    return k + ((x.numerator << k) < x.denominator)


def simplest_in_cell(mid, a, b, bound):
    """The unique interior rational of denominator <= bound, if any."""
    n, d = mid.numerator, mid.denominator
    p0, p1, q0, q1 = 0, 1, 1, 0
    while d:
        h, rem = divmod(n, d)
        p, q = h * p1 + p0, h * q1 + q0
        if q > bound:
            break
        x = F(p, q)
        if a < x < b:
            return x
        n, d = d, rem
        p0, p1, q0, q1 = p1, p, q1, q
    return mid


@lru_cache(maxsize=32768)
def hole(k, d, a, b):
    """A dyadic closed hole in a dyadic cell, at depth d."""
    w = (b - a) / (1 << (k + d))
    mid = (a + b) / 2
    if d % 2 == 0:
        u = mid - w / 2
    else:
        c = simplest_in_cell(mid, a, b, 1 << (d // 4))
        # w is dyadic, so this mesh is at most w/4.
        scale = 4 * w.denominator
        rounded = F((c.numerator * scale) // c.denominator, scale)
        u = min(max(rounded - w / 2, a), b - w)
    return u, u + w


@lru_cache(maxsize=1024)
def surviving_product(k, d):
    """Product of 1-rho_j for j < d."""
    # Iterative, including for endpoint paths much deeper than recursion limits.
    p = ONE
    for j in range(d):
        p *= 1 - F(1, 1 << (k + j))
    return p


@lru_cache(maxsize=16384)
def charge_cdf(k, x):
    if x == 0:
        return Z
    if x == 1:
        return F(1, 2)
    a, b, d, mass = Z, ONE, 0, Z
    p = ONE
    # At an odd depth >= 4*bit_length(q)-3, an interior x must be hit.
    qbits = x.denominator.bit_length()
    while d <= 4 * qbits + 1:
        if x == a:
            return mass
        if x == b:
            return mass + (b - a) / (2 * p)
        u, v = hole(k, d, a, b)
        p *= 1 - F(1, 1 << (k + d))
        if x < u:
            b = u
        else:
            mass += (u - a) / (2 * p)
            if x <= v:
                return mass
            a = v
        d += 1
    raise AssertionError(("rational endpoint not swallowed", k, x))


def charge(k, s):
    return sum((charge_cdf(k, b) - charge_cdf(k, a) for a, b in s), Z)


def cutoff(k, s):
    delta = max(b - a for a, b in s)
    d = 2 * (ceil_log_inv(delta) + 2)
    e = d * (k + 2) + d * (d - 1) // 2
    # eta = min(delta/2, 2^-(e+k+d)); every depth > N has width < eta.
    return max(d, ceil_log_inv(delta / 2), e + k + d)


def best(k, s):
    """Return (winner, overlap); tie by (depth, binary address)."""
    if not s:
        return None, Z
    limit = cutoff(k, s)
    stack = [(0, 0, Z, ONE, s)]
    value, key, win = Z, None, None
    while stack:
        d, index, a, b, part = stack.pop()
        if d > limit or (b - a) / (1 << (k + d)) < value:
            continue
        u, v = hole(k, d, a, b)
        score = length(clip(part, u, v))
        if score > value or (score and score == value and (d, index) < key):
            value, key, win = score, (d, index), (u, v)
        if part == ((a, b),):
            continue
        if v < b and (right := clip(part, v, b)):
            stack.append((d + 1, 2 * index + 1, v, b, right))
        if a < u and (left := clip(part, a, u)):
            stack.append((d + 1, 2 * index, a, u, left))
    if win is None:
        raise AssertionError(("no positive witness", k, s, limit))
    return win, value


def mechanism(eps, a, b):
    a, b = normalize(a), normalize(b)
    return allocate(eps, a, b)


@lru_cache(maxsize=8192)
def allocate(eps, a, b):
    if not 0 < eps < 1 or not a or not b:
        raise ValueError("reports must be nonempty and 0 < epsilon < 1")
    k = ceil_log_inv(eps / 16)
    t = eps / 8
    common = intersect(a, b)
    room = t - charge(k, common)
    if room <= 0:
        return prefix(common, 2 * t + F(1, 1 << (k - 1)))
    da, db = subtract(a, b), subtract(b, a)
    wa, _ = best(k, da)
    wb, _ = best(k, db)
    ap = prefix(clip(da, *wa), room) if wa else EMPTY
    bp = prefix(clip(db, *wb), room) if wb else EMPTY
    return normalize(common + ap + bp)


# Independent output oracle: integrate the indicator on every endpoint atom.
def utility(out, s):
    coords = sorted({p for seq in (out, s) for interval in seq for p in interval})
    answer = Z
    for l, r in zip(coords, coords[1:]):
        if any(a <= l and r <= b for a, b in out) and any(a <= l and r <= b for a, b in s):
            answer += r - l
    return answer


def random_set(rng):
    g = rng.choice((13, 24, 31, 64, 101, 256))
    bits = rng.sample(range(g + 1), 2 * rng.randint(1, 4))
    bits.sort()
    return tuple((F(a, g), F(b, g)) for a, b in zip(bits[::2], bits[1::2]))


def bits_set(mask, n):
    return normalize((F(i, n), F(i + 1, n)) for i in range(n) if mask >> i & 1)


def cases(seed, n, structured_reps):
    rng = Random(seed)
    # Exhaust all reports and deviations on a five-atom domain, for two budgets.
    grid = [bits_set(i, 5) for i in range(1, 32)]
    for eps in (F(1, 9), F(3, 5)):
        for a, b, x in product(grid, repeat=3):
            yield "exhaustive-grid", eps, a, b, x

    for i in range(n):
        eps = rng.choice((F(1, 10000), F(1, 9), F(1, 3), F(2, 3), F(19, 20)))
        a, b, x = random_set(rng), random_set(rng), random_set(rng)
        kind = i % 10
        k = ceil_log_inv(eps / 16)
        u, v = hole(k, 0, Z, ONE)
        h = (v - u) / rng.choice((8, 16, 32))
        if kind == 0:
            label = "independent-nondyadic"
        elif kind == 1:
            label = "split-equivalent"
            x = tuple(piece for l, r in a for piece in ((l, (l+r)/2), ((l+r)/2, r)))
        elif kind == 2:
            label = "drop-component"
            x = tuple(p for j, p in enumerate(a) if j != 0) or prefix(a, length(a)/2)
        elif kind == 3:
            label = "window-boundary-shrink"
            a, b, x = ((u-h, v+h),), ((u, v),), ((u+h, v-h),)
        elif kind == 4:
            label = "window-boundary-expand"
            a, b, x = ((u, v),), ((u-h, v),), ((u-h, v+h),)
        elif kind == 5:
            label = "hide-outside-pool-common"
            # Ancestor complement contains positive charge in each surviving cell.
            a, b = ((Z, F(3, 4)),), ((Z, v+h),)
            x = ((u, F(3, 4)),)
        elif kind == 6:
            label = "hide-pool-common-with-exclusive"
            a, b, x = ((u-h, v+h),), ((u, v),), ((u-h, u), (v, v+h))
        elif kind == 7:
            label = "disjoint-or-touch-and-false-common"
            a, b, x = ((Z, u),), ((u + h*(i % 2), ONE),), ((Z, v+h),)
        elif kind == 8:
            label = "identical-or-subset"
            b = a if (i//10) % 2 else normalize(a + b)
        else:
            label = "deep-rational-narrow"
            scale = 1 << rng.randint(14, 160)
            c, r = F(rng.randint(1, 100), 101), F(1, scale)
            a, b, x = ((c-r, c+r),), ((c, c+r),), ((c-r, c),)
        yield label, eps, a, b, x

    # Invert the charge exactly inside the chosen cell's affine *mass coordinate*
    # by locating a charge-flat gap and using its CDF value as t. Epsilon also
    # determines k; retain only witnesses whose budget maps to the same pool.
    tested = 0
    for k0 in range(5, 13):
        for j in range(1, structured_reps + 1):
            j = rng.randrange(4, 1 << (k0 + 3), 4)
            anchor = F(j, 1 << (2*k0 + 1))
            eps0 = 8 * charge_cdf(k0, anchor)
            if not 0 < eps0 < 1 or ceil_log_inv(eps0 / 16) != k0:
                continue
            a, b = ((Z, F(3, 4)),), ((Z, anchor),)
            x = ((Z, anchor/2), (F(1, 2), F(3, 4)))
            assert charge(k0, intersect(a, b)) == eps0 / 8
            yield "exact-charge-threshold", eps0, a, b, x
            for eps in (eps0 * F(1023, 1024), eps0 * F(1025, 1024)):
                if 0 < eps < 1 and ceil_log_inv(eps / 16) == k0:
                    yield "near-charge-threshold", eps, a, b, x
            tested += 1
    assert tested, "no exact charge boundary cases generated"


def check(a, b, x, eps):
    f = mechanism(eps, a, b)
    g = mechanism(eps, x, b)
    if len(x) != len(normalize(x)):
        assert g == mechanism(eps, normalize(x), b), "report representation changed output"
    for out, p, q in ((f, a, b), (g, x, b)):
        assert out == normalize(out) and out and all(Z <= l < r <= ONE for l, r in out), "domain"
        assert out == mechanism(eps, q, p), "symmetry"
        assert utility(out, CAKE) < eps, "budget"
        assert utility(out, normalize(p)) > 0 and utility(out, normalize(q)) > 0, "positivity"
    assert utility(g, normalize(a)) <= utility(f, normalize(a)), "DSIC first agent"
    deviated_b = mechanism(eps, a, x)
    assert utility(deviated_b, normalize(b)) <= utility(f, normalize(b)), "DSIC second agent"


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--seed", type=int, default=386375)
    p.add_argument("--randomized", type=int, default=12000)
    p.add_argument("--threshold-attempts-per-scale", type=int, default=30)
    args = p.parse_args()
    print(f"T1 exact Fraction fuzzer: seed={args.seed}", flush=True)
    counts = Counter()
    for label, eps, a, b, x in cases(args.seed, args.randomized, args.threshold_attempts_per_scale):
        try:
            check(a, b, x, eps)
        except AssertionError as e:
            raise AssertionError((str(e), label, eps, a, b, x)) from e
        counts[label] += 1
    for label, count in sorted(counts.items()):
        print(f"{label}: {count}")
    total = sum(counts.values())
    assert total >= 50000, total
    print(f"total cases: {total}")
    print("PASS: normalized nonempty output, symmetry, strict budget, positive utility, weak DSIC")
    print("violations: 0")


if __name__ == "__main__":
    main()
