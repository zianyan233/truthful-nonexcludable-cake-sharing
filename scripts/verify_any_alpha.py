#!/usr/bin/env python3
"""Standalone exact checks for the Omega Sprint lane (Python 3.10+, stdlib)."""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, product
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
DATA = HERE / "omega_any_alpha"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def load(name):
    directory = HERE if name == "witness-7-3-anonymous.json" else DATA
    blob = (directory / name).read_bytes()
    print(f"{name}: sha256={sha256(blob).hexdigest()}")
    return json.loads(blob)


def table7():
    d = load("witness-7-3-anonymous.json")
    require(d["cap"] == 3 and d["mode"] == "anonymous" and d["weights"] == [1]*7,
            "incorrect k=7 metadata")
    require(len(d["table"]) == 128**2, "incorrect k=7 array length")
    return dict(zip(product(range(128), repeat=2), d["table"]))


def restricted(name, k, cap, sizes):
    d = load(name)
    require((d["k"], d["cap"], d["sizes"], d["anonymous"]) == (k, cap, sizes, True),
            "incorrect restricted metadata")
    types = [x for x in range(1 << k) if x.bit_count() in sizes]
    c = {}
    for a, b, s in d["cells"]:
        require(a <= b and (a, b) not in c and a in types and b in types,
                ("bad cell", a, b))
        require(isinstance(s, int) and s >= 0 and s & ~(a | b) == 0,
                ("bad support", a, b, s))
        c[a, b] = c[b, a] = s
    return types, c


def verify_table(label, types, k, cap, f):
    n = len(types)
    require(len(f) == n*n, "incorrect profile count")
    ratio = Fraction(1)
    hitting = 0
    for a, b in product(types, repeat=2):
        s = f[a, b]
        require(type(s) is int and 0 <= s < (1 << k) and s.bit_count() <= cap,
                ("invalid outcome", label, a, b, s))
        require(s == f[b, a], ("not anonymous", label, a, b))
        for t in a, b:
            if t:
                hit = (t & s).bit_count()
                require(hit, ("not hitting", label, a, b, t))
                hitting += 1
                ratio = min(ratio, Fraction(hit, t.bit_count()))
    # For each ordered unilateral line, compare each true payoff with
    # every distinct reachable outcome. Duplicate reports induce exactly
    # the same comparison; the count below includes those multiplicities.
    cnt = [int.bit_count(x) for x in range(1 << k)]
    distinct_checks = 0
    for i in (0, 1):
        for b in types:
            line = [f[a, b] if i == 0 else f[b, a] for a in types]
            menu = set(line)
            for a, s in zip(types, line):
                score = cnt[a & s]
                for x in menu:
                    if score < cnt[a & x]:
                        raise ValueError(("DSIC violation", label, i, a, b, s, x))
                distinct_checks += len(menu)
    print(f"{label}: {n*n:,} profiles; {hitting:,} hits; "
          f"{2*n**3:,} unilateral comparisons ({distinct_checks:,} distinct by cell/agent); "
          f"ratio={ratio}")
    return ratio


def inspect7(f):
    f = {(a, b): s & (a | b) for (a, b), s in f.items()}
    require(verify_table("7:3 support-pruned", range(128), 7, 3, f) == Fraction(1, 6), "ratio")
    require(f[1,126] == 65, "tight cake profile")
    triples = {s for s in f.values() if s.bit_count() == 3}
    require(len(triples) == 35, "not all triples attained after pruning")
    single = [1 << j for j in range(7)]
    sizes = Counter(f[a,b].bit_count() for a,b in product(single, repeat=2) if a != b)
    require(sizes == {2: 42}, ("distinct singleton outcomes", sizes))
    require(all(f[a,a] == a for a in single), "singleton diagonal")
    pairs = [x for x in range(128) if x.bit_count() == 2]
    sizes = Counter(f[a,b].bit_count() for a,b in product(pairs, repeat=2) if not a & b)
    require(sizes == {2: 210}, ("disjoint pair outcomes", sizes))
    menus = []
    for b in [0, *single, 127]:
        masks = {f[a,b] for a in range(128)}
        maximal = sorted(s for s in masks if not any(s != t and s & t == s for t in masks))
        menus.append(len(maximal))
        print(f"7:3 pruned opponent {b}: F(full,b)={f[127,b]}; maximal menu={maximal}")
    require(menus == [15,6,6,6,6,6,5,5,34], ("opponent menus", menus))
    require(104 not in {f[a,127] for a in range(128)}, "missing full-opponent triple")
    return f


def verify_cap_two():
    "Ordered four-label proof; no empty types and no anonymity."
    path = DATA / "cap-two-ordered-deletions.txt"
    seq = list(map(int, path.read_text().split()))
    require(len(seq) == 56*5, "cap-two certificate length")
    cells = {(a, b): {s for s in range(1, 16) if s.bit_count() <= 2 and s & a and s & b}
             for a, b in product(range(1, 15), repeat=2)}
    require(cells[3,12] == {5, 6, 9, 10}, "cap-two anchor domain")
    cells[3,12] = {5}
    for a, b, x, c, d in zip(*(iter(seq),)*5):
        p, q = (a,b), (c,d)
        indices = [i for i in (0,1) if p[i] != q[i]]
        require(len(indices) == 1 and x in cells[p] and bool(cells[q]),
                ("malformed deletion", p, x, q))
        i = indices[0]
        for y in cells[q]:
            require((p[i]&x).bit_count() < (p[i]&y).bit_count() or
                    (q[i]&y).bit_count() < (q[i]&x).bit_count(),
                    ("invalid deletion", p, x, q, y))
        cells[p].remove(x)
    require(not cells[6,10], "cap-two proof did not empty the final domain")
    # On the affine hyperplane of four Fano points with high bit 1,
    # every projective line has at most two points.
    cap = {4,5,6,7}
    lines = [t for t in combinations(range(1,8),3) if t[0]^t[1]^t[2] == 0]
    require(len(lines) == 7 and max(len(cap.intersection(t)) for t in lines) == 2,
            "bad Fano restriction")
    print("56 exact ordered deletions refute cap-two on four labels and Fano-line-only triples")


def condorcet(a, b):
    s, t = 7 ^ a, 7 ^ b
    if s & t or not s or not t:
        good = (s & t) or s or t or 1
        omit = good & -good
    else:
        if s.bit_count() != 1:
            s, t = t, s
        i = s.bit_length() - 1
        nxt = 1 << ((i+1) % 3)
        omit = nxt if t & nxt else s
    return 7 ^ omit


def gating_example(f, k, cap):
    # Opponent singleton block zero. Put a full ballot in an omitted
    # block x, and singleton ballots in all remaining nonzero blocks.
    def run(a, b):
        support = lambda v: sum(1 << j for j in range(k) if v[j])
        outer = f[support(a), support(b)]
        parts = [f[a[j], b[j]] if outer >> j & 1 else 0 for j in range(k)]
        return outer, parts
    b = [1] + [0]*(k-1)
    outer = f[((1 << k)-1) ^ 1, 1]
    x = next(j for j in range(1,k) if not outer >> j & 1)
    a = [0] + [1]*(k-1)
    a[x] = (1 << k)-1
    dev = [0]*k
    dev[x] = a[x]
    ot, st = run(a, b)
    od, sd = run(dev, b)
    u = sum((v & w).bit_count() for v,w in zip(a,st))
    v = sum((v & w).bit_count() for v,w in zip(a,sd))
    require(u <= cap-1 and v >= cap and u < v, ("gating counterexample", k))
    print(f"OR-depth-two k={k}: true={a}, opponent={b}, deviation={dev}; "
          f"outer={ot}->{od}, output={st}->{sd}, payoff={u}->{v}")


def independent(mask):
    span = {0}
    for j in range(mask.bit_length()):
        if mask >> j & 1:
            v = j+1
            if v in span:
                return False
            span |= {v ^ x for x in span}
    return True


def binary_counterexample(k, m):
    # Direct, non-OR candidate: use the whole reported masks; choose
    # independent labels maximizing (minimum approvals, total approvals),
    # then fix ties by minimum integer mask. Restrict to report support.
    allowed = [s for s in range(1 << k) if s.bit_count() <= m and independent(s)]
    def outcome(a,b):
        return max((s for s in allowed if s & ~(a|b) == 0),
                   key=lambda s: (min((a&s).bit_count(),(b&s).bit_count()),
                                  (a&s).bit_count()+(b&s).bit_count(), -s))
    # Fixed small cores suffice (do not enumerate all profiles at k=15).
    for b in range(1, min(1 << k, 64)):
        line = [outcome(a,b) for a in range(1, min(1 << k,64))]
        for a,s in enumerate(line,1):
            for d,t in enumerate(line,1):
                u,v = (a&s).bit_count(), (a&t).bit_count()
                if u < v:
                    print(f"binary independent leximin {k}:{m}: "
                          f"(true,opp,dev)=({a},{b},{d}), output={s}->{t}, payoff={u}->{v}")
                    return
    raise ValueError(("no greedy counterexample", k, m))


def main():
    print("Mask labels are zero-based; scores below are label counts.")
    one = {(a,b): 1 for a,b in product(range(2), repeat=2)}
    require(verify_table("1:1 control", range(2), 1, 1, one) == 1, "ratio")
    f = table7()
    require(verify_table("7:3 full", range(128), 7, 3, f) == Fraction(1,6), "ratio")
    g = inspect7(f)
    types, h = restricted("witness-8-3-sizes-1-2-3.json", 8, 3, [1,2,3])
    require(verify_table("8:3 only sizes 1,2,3", types, 8, 3, h) == Fraction(1,3), "ratio")
    types, h = restricted("witness-9-4-sizes-1-2-3.json", 9, 4, [1,2,3])
    require(verify_table("9:4 only sizes 1,2,3", types, 9, 4, h) == Fraction(1,3), "ratio")
    verify_cap_two()
    c = {(a,b): condorcet(a,b) for a,b in product(range(8), repeat=2)}
    require(verify_table("3:2 Condorcet control", range(8), 3, 2, c) == Fraction(1,2), "ratio")
    gating_example(c, 3, 2)
    gating_example(g, 7, 3)
    for k,m in [(3,2), (7,3), (9,4), (10,4), (15,4)]:
        binary_counterexample(k,m)
    print("PASS (does not assert full-domain 8:3, 9:4, or existence at every budget)")


if __name__ == "__main__":
    main()
