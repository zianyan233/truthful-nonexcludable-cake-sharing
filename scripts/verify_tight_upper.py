#!/usr/bin/env python3
"""Exact stdlib-only replay. Usage: python3 -B verify_tight_upper.py."""
from bisect import bisect_right
from fractions import Fraction as Q
from itertools import product
from math import lcm
from pathlib import Path
import gzip
import json

HERE = Path(__file__).resolve().parent

ALPHAS = tuple(map(Q, ('1/2','2/3','3/4','4/5')))

def layout(mode):
    k = 16 if mode.startswith('three') else 8
    I = (1 << k)-1
    R,Y,Z = (sum(1<<c for c in range(k) if c & flag) for flag in (1,2,4))
    L = I ^ R
    old = {sum(1<<c for c in range(k) if b>>(c%4)&1) for b in range(1,16)}
    masks = old | {Z,I^Z,Y&Z,I^(Y&Z),Y|Z,I^(Y|Z),L&Z,R&Z}
    if k == 16:
        V = sum(1<<c for c in range(k) if c&8)
        r3 = R & ~(Z if mode=='three_z' else Y)
        masks |= {r3,V,I^V,Y&V,I^(Y&V),Z&V,I^(Z&V),L&V,R&V}
        roots = [(L,R,Y),(L&~Y,R,Z),(L,r3,V)]
    elif mode == 'vertex':
        roots = [(L,R,Y),(I^Y,Y,Z)]
    else:
        roots = [(L,R,Y),(*{
            'enlarge':(L|Y,R),
            'miss_left':(L&~Y,R),
            'miss_all':(I^Y,R),
            'complement':(I^Y,Y),
        }[mode],Z)]
    return k,I,L,R,sorted(masks),roots

def vertex(a,u,v):
    # Existing Y1-selected left/right each have mass a/2; unselected (1-a)/2.
    # Specify the two Z-selected masses in L; the complementary roots fix R.
    s = (Q(1,2) if u else a-Q(1,2))*(1-a)
    z_left = [s, a/2-s if v else (a-Q(1,2))*a]
    w = [Q(0)]*8
    for s in range(2):
        pair = a if s else 1-a
        zz = z_left[s]
        for r, amount in enumerate((zz,a*pair-zz)):
            w[r+2*s+4]=amount
            w[r+2*s]=pair/2-amount
    return tuple(w)

def formula(weights,cap,profiles,exact=False):
    """One or more choices per row; all chosen variables obey all DSIC comparisons."""
    n=1<<len(weights)
    W=[sum(w for j,w in enumerate(weights) if m>>j&1) for m in range(n)]
    good=[m for m in range(n) if (W[m]==cap if exact else W[m]<=cap)]
    rows={}
    clauses=[]
    top=0
    for p in sorted(profiles):
        a=[x for x in good if all(not b or 2*W[x&b]>W[b] for b in p)]
        row=dict(zip(a,range(top+1,top+len(a)+1)))
        rows[p]=row; clauses.append(list(row.values()));top+=len(row)
    for i in range(2):
        lines={}
        for p,row in rows.items():
            lines.setdefault(p[1-i],[]).append((p[i],row))
        for c in sorted(lines):
            line=lines[c]
            if len(line)<2: continue
            menu=sorted(set().union(*(row for _,row in line)))
            av=dict(zip(menu,range(top+1,top+1+len(menu))))
            top+=len(menu)
            for b,row in line:
                keys=sorted({W[b&a] for a in menu}-{0})
                lev=dict(zip(keys,range(top+1,top+1+len(keys))))
                top+=len(keys)
                clauses.extend([-lev[y],lev[x]] for x,y in zip(keys,keys[1:]))
                clauses.extend([-v,lev[W[b&a]]] for a,v in av.items() if W[b&a])
                for a,u in row.items():
                    clauses.append([-u,av[a]])
                    j=bisect_right(keys,W[b&a])
                    if j<len(keys): clauses.append([-u,-lev[keys[j]]])
    return clauses

W=lambda n:(1,)*n
CASES = {0:(W(7),5),1:(W(7),6),2:(W(8),6),3:((1,2,2,3),6),4:((1,1,2,2,4),8),
         5:((1,1,1,2,5),8),6:((1,1,2,3,3),8),7:((1,1,1,1,1,3),6),
         8:((1,1,1,1,1,1,2),6),9:(W(8),7)}

def require(ok, diagnostic):
    if not ok:
        raise ValueError(diagnostic)

def check_adaptive(rec):
    a, mode = Q(rec['alpha']), rec['mode']
    k,I,L,R,B,roots = layout(mode)
    uv=rec.get('uv')
    if mode == 'vertex':
        require(tuple(map(Q,rec['weights'])) == vertex(a,*uv), ('vertex',rec['alpha'],uv))
    p,v = a.numerator,a.denominator
    w=list(map(Q,rec['weights']))
    x=list(map(Q,rec['outcomes']))
    require(len(w)==k and len(x)==k*len(B)**2,('adaptive shape',a,mode))
    den=lcm(v,*(q.denominator for q in w+x))
    w,x=([int(q*den) for q in t] for t in (w,x))
    ind={m:[j for j in range(k) if m>>j&1] for m in B}
    u=lambda row,m:sum(row[j] for j in ind[m])
    require(all(t>=0 for t in w) and 2*u(w,L)==2*u(w,R)==den,('atom lengths',a,mode))
    ws={b:u(w,b) for b in B}
    values={}
    for j,r in enumerate(product(B,repeat=2)):
        row=x[k*j:k*(j+1)]
        require(sum(row)*v<=p*den and all(0<=b<=t for b,t in zip(row,w)),('outcome',a,mode,r))
        scores=values[r]={b:u(row,b) for b in B}
        for b in r:
            require(v*scores[b]>=p*ws[b],('welfare',a,mode,r,b))
        for b,c,y in roots:
            if r==(b,c):
                require(all(t==(w[i] if y>>i&1 else 0) for i,t in enumerate(row)),('root',a,mode,r))
    for (b,c),scores in values.items():
        for d in B:
            require(scores[b]>=values[d,c][b] and scores[c]>=values[b,d][c],
                    ('DSIC',a,mode,b,c,d))
    return len(values),2*len(values)*(len(B)-1)

def contradiction(clause, antecedents):
    """Recompute unit propagation; positive hints select the input clauses."""
    assigned={-lit for lit in clause}
    pending=list(antecedents)
    while pending:
        rest=[]
        grew=False
        for c in pending:
            unset=[]
            for lit in c:
                if lit in assigned:
                    break
                if -lit not in assigned:
                    unset.append(lit)
            else:
                if not unset:
                    return True
                if len(unset)==1:
                    assigned.add(unset[0])
                    grew=True
                else:
                    rest.append(c)
        if not grew:
            return False
        pending=rest
    return False

def check_fiber(rec):
    w,cap,ps,trace=rec['weights'],rec['cap'],rec['profiles'],rec['proof']
    ps=list(map(tuple,ps))
    require(len(ps)==len(set(ps)) and bool(ps) and all(len(p)==2 and all(0<=b<1<<len(w) for b in p) for p in ps),
            ('invalid profiles',w))
    cs=formula(w,cap,ps,exact=rec.get('exact',False))
    if [] in cs:
        require(not trace,('unexpected trace for an initial empty clause',w))
        return len(ps),0
    known={i:c for i,c in enumerate(cs,1)}
    maxvar=max(abs(x) for c in cs for x in c)
    last=len(cs); empty=False
    for line in trace:
        i,*body=map(int,line.split())
        require(i>last and not empty and body[-1]==0,('bad addition index or terminator',i))
        sep=body.index(0)
        c,h=body[:sep],body[sep+1:-1]
        require(all(0<abs(x)<=maxvar and -x not in c for x in c) and len(c)==len(set(c)),('bad clause',i))
        require(h and all(j in known for j in h),('bad RUP hint',i))
        require(contradiction(c,(known[j] for j in h)),('RUP failed',w,i))
        known[i]=c; last=i; empty=not c
    require(empty,('no contradiction',w,cap))
    return len(ps),len(trace)

def condorcet_keep(a,b):
    x,y=sorted((7^a,7^b))
    def successor(mask):
        return 1 if mask==4 else mask<<1
    if x&y:
        z=x&y
        o=z&-z
    elif not x:
        o=(y&-y) or 1
    elif x.bit_count()==y.bit_count()==1:
        o=y if y==successor(x) else x
    else:
        o=successor(x if x.bit_count()==1 else y)
    return 7^o

def check_control():
    keep=condorcet_keep
    s=lambda a,b:(a&b).bit_count()
    worst=min(Q(s(keep(a,b),a),a.bit_count()) for a in range(1,8) for b in range(8))
    require(worst==Q(1,2),'three-fiber ratio')
    for a,b in product(range(8),repeat=2):
        c=keep(a,b)
        require(c.bit_count()==2,'three-fiber budget')
        for d in range(8):
            require(s(c,a)>=s(keep(d,b),a) and s(c,b)>=s(keep(a,d),b),'three-fiber DSIC')
    for i,triples in [(0,2),(1,1),(2,2)]:
        w,cap=CASES[i]
        require(len(w)-triples==cap and 3*triples<=len(w),('padding arithmetic',w,cap))
    print('Three-label block exact ratio 1/2, all 64 profiles and 896 nonidentity deviations checked.')

# Small ordered fragments ruling out even a weak half share. The
# archived strict-majority certificates are unchanged.
HALF_OBSTRUCTIONS = {
    3: ((2, 12), (10, 4), (10, 12)),
    4: ((5, 17), (5, 25), (9, 21), (20, 8), (20, 25), (24, 4),
        (24, 13), (24, 21), (29, 1), (29, 13), (29, 17), (29, 21), (29, 25)),
    5: ((8, 23), (24, 7), (24, 23)),
}


def check_weak_half_obstructions():
    for tag, profiles in HALF_OBSTRUCTIONS.items():
        w, cap = CASES[tag]
        W = [sum(v for j, v in enumerate(w) if m >> j & 1)
             for m in range(1 << len(w))]
        rows = {p: {x for x, cost in enumerate(W)
                    if cost <= cap and all(2*W[x & b] >= W[b] for b in p)}
                for p in profiles}
        require(all(rows.values()), ('expected nonempty starting domains', w))
        arcs = [(p, q, i) for p, q in product(profiles, repeat=2)
                for i in (0, 1) if p[i] != q[i] and p[1-i] == q[1-i]]
        deleted = 0
        while all(rows.values()):
            before = deleted
            for p, q, i in arcs:
                a, b = p[i], q[i]
                # A pair of outcomes must satisfy both DSIC comparisons.
                kept = {x for x in rows[p] if any(
                    W[x & a] >= W[y & a] and W[y & b] >= W[x & b]
                    for y in rows[q])}
                deleted += len(rows[p]) - len(kept)
                rows[p] = kept
                if not kept:
                    break
            require(deleted > before, ('weak half elimination stalled', w))
        print(f'Fiber {w}, at most {cap}: weak half UNSAT, '
              f'{len(profiles)} profiles, {deleted} exact deletions.')


def check_weighted_half_witness():
    w, cap = CASES[8]
    require(w == (1,1,1,1,1,1,2) and cap == 6, 'weighted block metadata')
    n = 1 << len(w)
    W = [sum(v for j, v in enumerate(w) if m >> j & 1) for m in range(n)]
    table = [[(1 << 6) | condorcet_keep(a & 7, b & 7)
              | (condorcet_keep((a >> 3) & 7, (b >> 3) & 7) << 3)
              for b in range(n)] for a in range(n)]
    transposed = list(zip(*table))
    # Evaluate every alternate report for each role against its true ballot.
    scores = [[W[a & v] for v in range(n)] for a in range(n)]
    tight = False
    for a, b in product(range(n), repeat=2):
        out = table[a][b]
        require(W[out] == cap, 'weighted witness cap')
        ua, ub = scores[a][out], scores[b][out]
        require(2*ua >= W[a] and 2*ub >= W[b], 'weighted witness share')
        tight |= bool(a and 2*ua == W[a])
        require(ua >= max(map(scores[a].__getitem__, transposed[b]))
                and ub >= max(map(scores[b].__getitem__, table[a])),
                'weighted witness DSIC')
    require(tight, 'weighted witness ratio not tight')
    print(f'Fiber {w}, at most {cap}: exact ratio 1/2, {n*n} profiles, '
          f'{2*n*n*(n-1)} nonidentity deviations.')


def check_dual(rec):
    require(rec['rows']==['budget_at_L_Y','DSIC_second_Y_against_R_at_L_Y',
                          'DSIC_first_L_against_Y_complement_at_L_Y','capacity_inside_L_intersect_Y'],
            'wrong dual rows')
    z=rec['coefficients']
    require(len(z)==4 and all(type(c) is int and c>=0 for c in z),'dual multipliers')
    k,_,L,R,_,roots=layout('vertex')
    Y,Z=roots[0][2],roots[1][2]
    for j in range(k):
        bit=1<<j
        co=z[0]-z[1]*bool(Y&bit)-z[2]*bool(L&bit)+z[3]*bool(L&Y&bit)
        require(co==int(bool(R&~Y&bit)),('wrong dual coefficient',j,co))
    expected={(a,u,1) for a in ALPHAS for u in (0,1) if u or a!=Q(1,2)}
    require({(Q(a),u,v) for a,u,v in rec['forbidden']}==expected,'incomplete forbidden vertices')
    for aa,u,v in rec['forbidden']:
        a=Q(aa)
        yl=(Q(1,2) if u else a-Q(1,2))*(1-a)
        zh=(Q(1,2) if v else a-Q(1,2))*a
        rhs=z[0]*a-z[1]*a-z[2]*(yl+zh)+z[3]*a/2
        require(rhs<0,('nonnegative Farkas right side',aa,u,v,rhs))
        print(f'Farkas {a} raw vertex {(u,v)}: 0 <= {rhs} impossible.')

def main():
    with gzip.open(HERE/'omega_tight_certificates.json.gz','rt',encoding='utf-8') as f:
        dataset=json.load(f)
    keys=set()
    for r in dataset['adaptive']:
        key=(Q(r['alpha']),r['mode'],tuple(r.get('uv') or ()))
        require(key not in keys,('duplicate LP certificate',key))
        keys.add(key)
        n,d=check_adaptive(r)
        print(f'LP {key[0]} {key[1]} {key[2]}: optimum {key[0]}, {n} profiles, {d} deviations.')
    require({(a,m,()) for a,m in product(ALPHAS,('enlarge','miss_left','miss_all','complement','three_y','three_z'))}
            | {(a,'vertex',(u,v)) for a,u,v in product(ALPHAS,(0,1),(0,1))} == keys,
            'wrong LP points')
    check_dual(dataset['dual'])
    for tag,r in sorted(dataset['fiber'].items(),key=lambda item:int(item[0])):
        w,cap=CASES[int(tag)]
        require((tuple(r['weights']),r['cap'])==(w,cap),('wrong fiber key',tag))
        n,c=check_fiber(r)
        bound='exactly' if r.get('exact') else 'at most'
        print(f'Fiber {w}, {bound} {cap}: strict majority UNSAT, {n} profiles, {c} RUP additions.')
    require({'0','1','3','4','5','6','7','8'}<=set(dataset['fiber']),'missing core fiber cases')
    require(not any(r.get('exact') for k,r in dataset['fiber'].items() if k!='1'),'unexpected exact-cap qualifier')
    check_control()
    check_weak_half_obstructions()
    check_weighted_half_witness()
    print('PASS')
if __name__=='__main__':
    main()
