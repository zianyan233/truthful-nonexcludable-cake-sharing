"""Exact linear model for a partition refined by one observed outcome.

Only the optional certificate generator below requires third-party packages.
The LP itself and its checker accept and verify only exact rational arithmetic.
"""
from fractions import Fraction as F
from math import lcm
from itertools import product


def cases():
    for e in (F(1,3),F(2,5),F(1,2),F(3,5),F(5,8)):
        yield (e, F(3,8), F(3,8), e/2)
        yield (e, F(1,2), F(1,2), e/2)
        yield (e, F(3,8), F(3,8), e/2-F(1,24))


def build(e, a, b, x):
    """A x A' / B x B' / U; first and third cells are observed selections.

    Inequalities have the form dot(row,z) <= rhs. z[0] is gamma.
    Coordinates fixed by exact PO or the observed outcome are eliminated.
    """
    widths = [x, a-x, e-x, b-e+x, 1-a-b]
    if not all(t > 0 for t in widths[:4]) or widths[-1] < 0:
        raise ValueError('nondegenerate selected/unselected slices required')
    if not widths[-1]:
        widths.pop()
    D = lcm(e.denominator, *(p.denominator for p in widths))
    W = [int(D*p) for p in widths]
    cap = int(D*e)
    k = len(W)
    N = 1 << k
    J = [tuple(j for j in range(k) if (m >> j) & 1) for m in range(N)]
    mass = [sum(W[j] for j in jj) for jj in J]
    rows, coords, scores = [], {}, {}
    count = 1

    def add(items, b):
        row = {}
        for i, v in items:
            row[i] = row.get(i,0)+v
        row = {i:v for i,v in row.items() if v}
        if row or b < 0:
            rows.append((row,b))

    for r,s in product(range(1,N),repeat=2):
        u, h = r|s, r&s
        v = [0]*k
        for j,w in enumerate(W):
            if (r,s) == (3,12):
                v[j] = w if j in (0,2) else 0
            elif j not in J[u]:
                continue
            elif mass[u] <= cap or (mass[h] <= cap and j in J[h]):
                v[j] = w
            elif mass[h] >= cap and j not in J[h]:
                continue
            else:
                v[j] = -count
                add(((count,-1),),0)
                add(((count,1),),w)
                count += 1
        coords[r,s] = v
        for t in range(N):
            scores[r,s,t] = (sum(v[j] for j in J[t] if v[j] >= 0),
                             tuple(-v[j] for j in J[t] if v[j] < 0))
        for t, value in ((u,min(cap,mass[u])), (h,min(cap,mass[h]))):
            q, ids = scores[r,s,t]
            add(((i,1) for i in ids),value-q)
            add(((i,-1) for i in ids),q-value)

    add(((0,-1),),0)
    for r,s in coords:
        for t, role in ((r,0),(s,1)):
            base, ids = scores[r,s,t]
            add([(0,mass[t])]+[(i,-1) for i in ids],base)
            for d in range(1,N):
                if d == t:
                    continue
                c, more = scores[(d,s,t) if role == 0 else (r,d,t)]
                add([(i,1) for i in more]+[(i,-1) for i in ids],base-c)
    return count, rows


def check(case, data):
    n, rows = build(*case)
    z = list(map(F,data['primal']))
    if len(z) != n or any(sum(v*z[i] for i,v in a.items()) > b for a,b in rows):
        raise ValueError(f'{case}: invalid primal')
    if z[0] <= 0:
        raise ValueError(f'{case}: primal does not have positive ratio')
    lhs, rhs = [F(0)] * n, F(0)
    seen = set()
    for i, s in data['dual']:
        lam = F(s)
        if i in seen or not 0 <= i < len(rows) or lam <= 0:
            raise ValueError(f'{case}: invalid dual weight')
        seen.add(i)
        a, b = rows[i]
        for j,v in a.items():
            lhs[j] += v*lam
        rhs += b*lam
    if lhs[0] != 1 or any(lhs[1:]) or rhs != z[0]:
        raise ValueError(f'{case}: dual does not certify sharpness')
    return z[0], n, len(rows), len(seen)


def generate():
    import scipy.optimize as opt
    import scipy.sparse as sp
    from pathlib import Path
    import gzip
    import json
    out = Path(__file__).resolve().parent / 'certificates' / 'adaptive.json.gz'
    results = []
    for case in cases():
        n, rows = build(*case)
        loc, col, val = [], [], []
        for i,(a,b) in enumerate(rows):
            for j,v in a.items():
                loc.append(i)
                col.append(j)
                val.append(v)
        mat = sp.coo_matrix((val,(loc,col)),shape=(len(rows),n)).tocsc()
        res = opt.linprog([-1]+[0]*(n-1), A_ub=mat, b_ub=[b for a,b in rows],
                          bounds=(None,None), method='highs')
        if not res.success:
            raise RuntimeError((case,res.message))
        data = {'primal':[str(F(float(v)).limit_denominator(10**6)) for v in res.x],
                'dual':[(i,str(F(-float(v)).limit_denominator(10**6)))
                        for i,v in enumerate(res.ineqlin.marginals) if abs(v) > 1e-10]}
        print(case, check(case,data), flush=True)
        results.append(data)
    with gzip.open(out,'wt',encoding='ascii') as f:
        json.dump(results,f,separators=(',',':'))


if __name__ == '__main__':
    generate()
