#!/usr/bin/env python3
"""Exact checks for 004-bls-drop-po; Python 3.10+, standard library only."""

from collections import deque
from fractions import Fraction as F
from itertools import product


def check_overlap_algebra(denominator=10):
    """Enumerate feasible (c,x,y,z) and check the local implication exactly.

    Amounts here are integers in units of 1/denominator. The two recapture
    inequalities force both exclusive takes to vanish if z < c. Given u1>=c,
    they force z=c, regardless of the budget or any efficiency requirement.
    """
    count = 0
    for c in range(denominator + 1):
        for x in range(denominator - c + 1):
            for y in range(denominator - c - x + 1):
                for z in range(c + 1):
                    count += 1
                    recapture = (z >= min(c, z + y) and
                                 z >= min(c, z + x))
                    if recapture and z < c:
                        assert x == y == 0
                    if recapture and x + z >= c:
                        assert z == c
    return count


def check_triangle(s, gamma):
    """Check every dependency in the report's exact lower-bound certificate.

    x[i,j] and y[i,j] store proved lower bounds, not simulated allocations.
    Initial bounds use the promised normalized guarantee. A transport edge
    is valid only if the source's opposite exclusive bound covers the extra
    overlap, so its entire same-side bound carries across.
    """
    assert 0 < s < 1 and 0 < gamma <= s
    d = (1 - s) / 2
    delta = gamma * d
    n = -(-s // delta)  # exact ceiling
    h = s / n
    assert n >= 1 and 0 < h <= delta
    length = [d + k * h for k in range(n + 1)]
    x, y = {}, {}
    for t in range(n + 1):
        c = t * h
        for i in range(t, n + 1):
            j = n + t - i
            assert 0 < length[i] < 1 and 0 < length[j] < 1
            assert length[i] + length[j] == 1 + c
            assert 0 <= c <= min(length[i], length[j], s)
            if t == 0:
                x[i, j], y[i, j] = gamma * length[i], gamma * length[j]
            else:
                # The first edge fixes agent 2's report length; the second
                # fixes agent 1's. Each predecessor has overlap c-h.
                assert length[i-1] + length[j] - 1 == c - h
                assert length[i] + length[j-1] - 1 == c - h
                assert min(c, c - h + y[i-1, j]) == c
                assert min(c, c - h + x[i, j-1]) == c
                x[i, j], y[i, j] = x[i-1, j], y[i, j-1]
            assert x[i, j] >= delta and y[i, j] >= delta
    assert 2 * length[n] - 1 == s
    floor = s + x[n, n] + y[n, n]
    assert floor == s + 2 * delta > s
    assert len(x) == len(y) == (n + 1) * (n + 2) // 2
    return n, len(x), floor


def atom_search_at_spending(m, s):
    """Exact CSP on named indivisible atoms, grouped by support histogram.

    Removing unapproved atoms preserves truthful payoffs and can only
    reduce deviation payoffs. The recapture inequalities force selection
    of min(c,s) common atoms (see report); hence position obliviousness
    fixes the other two cell counts per histogram. For fixed opponent
    size, the two-minimum formula is both necessary (recapture) and
    sufficient (upper bound on any deviation).
    """
    profiles = [(a, b, c) for a in range(m + 1) for b in range(m + 1)
                for c in range(m + 1 - a - b) if a + c and b + c]
    domains = []
    for a, b, c in profiles:
        z = min(c, s)
        domains.append([(x, y, z) for x in range(a + 1)
                        for y in range(b + 1)
                        if x + y + z <= s and x + z and y + z])
    if not all(domains):
        return False, 0

    def supports(p, q, first, second):
        a, b, c = p
        d, e, f = q
        x, y, z = first
        X, Y, Z = second
        if b + c == e + f:  # fixed opponent of agent 1
            if x + z < min(a, X) + min(c, Y + Z):
                return False
            if X + Z < min(d, x) + min(f, y + z):
                return False
        if a + c == d + f:  # fixed opponent of agent 2
            if y + z < min(b, Y) + min(c, X + Z):
                return False
            if Y + Z < min(e, y) + min(f, x + z):
                return False
        return True

    adj = [dict() for _ in profiles]
    for i, (a, b, c) in enumerate(profiles):
        for j in range(i):
            d, e, f = profiles[j]
            if a + c != d + f and b + c != e + f:
                continue
            forward = {x: set() for x in domains[i]}
            reverse = {y: set() for y in domains[j]}
            for x, y in product(domains[i], domains[j]):
                if supports(profiles[i], profiles[j], x, y):
                    forward[x].add(y)
                    reverse[y].add(x)
            adj[i][j] = forward
            adj[j][i] = reverse

    def propagate(current, pending):
        queue = deque(pending)
        while queue:
            i, j = queue.popleft()
            support = adj[i][j]
            trimmed = {a for a in current[i] if support[a] & current[j]}
            if not trimmed:
                return False
            if trimmed != current[i]:
                current[i] = trimmed
                queue.extend((l, i) for l in adj[i] if l != j)
        return True

    nodes = 0

    def dfs(current, pending):
        nonlocal nodes
        nodes += 1
        if not propagate(current, pending):
            return None
        candidates = [i for i, d in enumerate(current) if len(d) > 1]
        if not candidates:
            return [next(iter(d)) for d in current]
        i = min(candidates, key=lambda j: (len(current[j]), -len(adj[j]), j))
        for a in sorted(current[i]):
            branch = current.copy()
            branch[i] = {a}
            solved = dfs(branch, ((j, i) for j in adj[i]))
            if solved is not None:
                return solved
        return None

    witness = dfs(list(map(set, domains)),
                  ((i, j) for i in range(len(adj)) for j in adj[i]))
    if witness is not None:
        verify_atom_witness(m, s, dict(zip(profiles, witness)))
    return witness is not None, nodes


def verify_atom_witness(m, s, table):
    """Independently check the literal rule on all named reports."""
    types = range(1, 1 << m)
    take = int.bit_count

    def first_atoms(mask, count):
        ans = 0
        for _ in range(count):
            bit = mask & -mask
            assert bit
            ans |= bit
            mask ^= bit
        return ans

    outcomes, payoff = {}, {}
    for w, v in product(types, repeat=2):
        cells = w & ~v, v & ~w, w & v
        shape = tuple(map(take, cells))
        x, y, z = table[shape]
        public = (first_atoms(cells[0], x) | first_atoms(cells[1], y) |
                  first_atoms(cells[2], z))
        outcomes[w, v] = public
        u = take(public & w), take(public & v)
        assert all(u) and take(public) <= s
        assert payoff.setdefault(shape, u) == u
    for w, v, lie in product(types, repeat=3):
        assert take(outcomes[w, v] & w) >= take(outcomes[lie, v] & w)
        assert take(outcomes[w, v] & v) >= take(outcomes[w, lie] & v)


def atom_search(m, k):
    nodes = 0
    for s in range(1, k + 1):
        sat, n = atom_search_at_spending(m, s)
        nodes += n
        if sat:
            return True, nodes
    return False, nodes


def main():
    print(f"overlap recapture: {check_overlap_algebra()} exact cell-count cases")
    for s, gamma in [(F(1, 10), F(1, 50)), (F(1, 2), F(1, 8)),
                     (F(2, 3), F(1, 10)), (F(9, 10), F(1, 10))]:
        n, states, floor = check_triangle(s, gamma)
        print(f"triangle s={s}, gamma={gamma}: N={n}, states={states}, "
              f"forced spending {floor} > {s}")
    for m in range(2, 5):
        for k in range(1, m + 1):
            sat, nodes = atom_search(m, k)
            print(f"whole atoms m={m}, k={k}: {'SAT' if sat else 'UNSAT'} "
                  f"(search nodes={nodes})")
            assert sat == (k == m)
    print("PASS")


if __name__ == "__main__":
    main()
