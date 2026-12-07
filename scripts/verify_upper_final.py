#!/usr/bin/env python3
"""Independent exact replay. Only imports Python's standard library."""
from bisect import bisect_right
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import gzip
import json

HERE = Path(__file__).resolve().parent

def require(condition, detail):
    if not condition:
        raise ValueError(detail)

def masses(weights):
    return [sum(w for j,w in enumerate(weights) if a >> j & 1)
            for a in range(1 << len(weights))]

def sat_formula(weights, cap, profiles, ratio, strict=False, anonymous=False, anchor=None):
    """Menu/utility-threshold CNF; negated higher thresholds enforce weak DSIC."""
    W = masses(weights)
    good = [m for m, cost in enumerate(W) if cost <= cap]
    rows, clauses, top = {}, [], 0
    num, den = ratio.numerator, ratio.denominator
    ballots={b:{x for x in good if b==0 or W[x&b]*den>=W[b]*num+int(strict)}
             for b in range(len(W))}
    for p in sorted(profiles):
        a = sorted(ballots[p[0]] & ballots[p[1]])
        if p == anchor:
            for status in range(4):
                ids = [j for j in range(len(weights)) if
                       ((p[0]>>j&1) + 2*(p[1]>>j&1)) == status]
                require(len({weights[j] for j in ids}) <= 1, 'anchor preserves weights')
                a = [x for x in a if [j for j in ids if x>>j&1] ==
                     ids[:sum(x>>j&1 for j in ids)]]
        if anonymous and p[::-1] in rows:
            rows[p] = rows[p[::-1]]
            continue
        rows[p] = dict(zip(a,range(top+1,top+len(a)+1)))
        clauses.append(list(rows[p].values()))
        top += len(a)
    for i in range(1 if anonymous else 2):
        lines = {}
        for p,row in rows.items():
            lines.setdefault(p[1-i],[]).append((p[i],row))
        for c in sorted(lines):
            line = lines[c]
            if len(line)<2: continue
            menu = sorted(set().union(*(row for _,row in line)))
            av = dict(zip(menu,range(top+1,top+1+len(menu))))
            top += len(menu)
            for b,row in line:
                keys = sorted({W[b&a] for a in menu}-{0})
                lev = dict(zip(keys,range(top+1,top+1+len(keys))))
                top += len(keys)
                clauses.extend([-lev[y],lev[x]] for x,y in zip(keys,keys[1:]))
                clauses.extend([-v,lev[W[b&a]]] for a,v in av.items() if W[b&a])
                for a,u in row.items():
                    clauses.append([-u,av[a]])
                    j = bisect_right(keys,W[b&a])
                    if j<len(keys): clauses.append([-u,-lev[keys[j]]])
    return clauses, rows, top

def validate_table(weights,cap,table):
    W = masses(weights)
    n = len(W)
    require(len(table)==n*n,'table size')
    worst = Q(1)
    for a,b in product(range(n),repeat=2):
        s = table[a*n+b]
        require(0<=s<n and W[s]<=cap, ('budget',a,b,s))
        for ballot in (a,b):
            if ballot: worst=min(worst,Q(W[s&ballot],W[ballot]))
        for d in range(n):
            require(W[s&a]>=W[table[d*n+b]&a] and W[s&b]>=W[table[a*n+d]&b],
                    ('DSIC',a,b,d))
    return worst

def rup(clauses, proof):
    if [] in clauses:
        require(not proof,'need no proof for an initial empty clause')
        return 0
    known = dict(enumerate(clauses,1))
    last, count, empty = len(known), 0, False
    maxvar = max(abs(lit) for c in clauses for lit in c)
    for line in proof:
        if not line.strip(): continue
        i,*body = map(int,line.split())
        require(i>last and not empty and body[-1]==0,('index',i))
        sep=body.index(0)
        clause,hints=body[:sep],body[sep+1:-1]
        require(len(set(clause))==len(clause) and
                all(0<abs(l)<=maxvar and -l not in clause for l in clause),('clause',i))
        require(hints and all(j in known for j in hints),('positive earlier hints',i))
        assigned={-l for l in clause}
        # LRAT's ordered positive hints describe successive unit propagations.
        conflict=False
        for j in hints:
            c=known[j]
            if any(l in assigned for l in c): continue
            unset=[l for l in c if -l not in assigned]
            if not unset:
                conflict=True
                break
            require(len(unset)==1,('nonunit hint',i,j))
            assigned.add(unset[0])
        require(conflict,('missing RUP conflict',i))
        known[i]=clause
        last,count,empty=i,count+1,not clause
    require(empty,'proof did not establish an empty clause')
    return count

BUDGETS = tuple(map(Q, ('1/3','1/2','2/3','3/4','4/5')))

def layout(mode, a, t):
    medium = mode.endswith('_medium')
    small = medium or mode.endswith('_small')
    mode = mode.removesuffix('_small').removesuffix('_medium')
    # (side, in initial output, is theta slice, in child output, in grandchild).
    depth = 1 if mode=='fixed1' else 2 if mode in ('fixed2','adaptive2') else 3
    codes=list(product(range(2),repeat=depth+2))
    k=len(codes)
    I=(1<<k)-1
    L,Y,H=(sum(1<<i for i, c in enumerate(codes) if c[j]==v)
            for j,v in ((0,0),(1,1),(2,1)))
    R=I^L
    L1,L0,R1,R0=L&Y,L&~Y,R&Y,R&~Y
    Z=(sum(1<<i for i,c in enumerate(codes) if c[3]) if depth>=2 else 0)
    V=(sum(1<<i for i,c in enumerate(codes) if c[4]) if depth>=3 else 0)
    # Interval realization of coarse L0,L1,R0,R1: each theta slice is
    # a terminal segment of L0 and R0, and an initial segment of L1 and R1.
    C=L0|(L1&H)
    M=L0|(L1&~H)|(R1&H)
    roots=[(L,R,Y)]
    if mode!='fixed1':
        second=(I^Y,Y) if mode in ('fixed2','fixed3','adaptive2','chain') else (C,I^C)
        roots.append((*second,Z))
    if depth==3:
        if mode=='nested_cross':
            T=M^(Z&~Y)
            third=(T,I^T)
        else:
            third=(L,R&~Y) if mode=='fixed3' else ((I^Z,Z) if mode=='chain' else (M,I^M))
        roots.append((*third,V))
    coarse=(L0,L1,R0,R1)
    B={sum(c for j,c in enumerate(coarse) if m>>j&1) for m in range(1,16)}
    # Include the eight split atoms, cross-splits and their complements.
    B|={C,M,L1&H,R1&H,Y&H,H}
    for j,T in enumerate(coarse):
        B|={T&H,T&~H}
    # Contiguous reports that strictly cross coarse atom boundaries.
    slabs=(L0&~H,L0&H,L1&H,L1&~H,R0&~H,R0&H,R1&H,R1&~H)
    B|={sum(slabs[i:j]) for i,j in ((1,3),(1,5),(3,5),(3,7),(5,7),(0,3),(5,8))}
    # Backup observations and mixed reports.
    if Z: B|={Z,Y&Z,Y|Z,L&Z,R&Z}
    if V: B|={V,Y&V,Z&V,L&V,R&V}
    B|={x for A,D,_ in roots for x in (A,D)}
    B|={I^x for x in (C,M,Y&H,H,Z,V) if 0<x<I}
    if small:
        B={I,Y,I^Y,L1&H,R1&H,*[x for A,D,_ in roots for x in (A,D)]}
        for cut in (Z,V):
            if cut: B|={cut,I^cut}
        if medium:
            B|={L0&H,R0&H,sum(slabs[1:3]),sum(slabs[3:5]),sum(slabs[5:7])}
    B=tuple(sorted(B-{0}))
    if mode.startswith('fixed'):
        # Independent slices of the four coarse atoms; Z,V sample each
        # portion of each coarse atom proportionally at their pinned roots.
        fixed=tuple(Q(1,2)*(a if y else 1-a)*(t if h else 1-t)*
                    prodprob(rest,a) for s,y,h,*rest in codes)
    else: fixed=None
    return codes, B, roots, fixed

def prodprob(bits,a):
    p=Q(1)
    for b in bits: p*=a if b else 1-a
    return p


def check_lp(rec):
    a,t,g=(Q(rec[k]) for k in ('alpha','theta','gamma'))
    codes,B,roots,fixed=layout(rec['mode'],a,t)
    k,n=len(codes),len(B)
    z=list(map(Q,rec['values']))
    require(len(z)==k*(1+n*n),'LP dimension')
    w=z[:k]
    require(all(x>=0 for x in w),'negative capacity')
    if fixed is not None: require(tuple(w)==fixed,'fixed geometry')
    for s in range(2):
        require(sum(x for x,c in zip(w,codes) if c[0]==s)==Q(1,2),'left/right masses')
        for y in range(2):
            S=[j for j,c in enumerate(codes) if c[:2]==(s,y)]
            require(sum(w[j] for j in S if codes[j][2])==t*sum(w[j] for j in S),'subdivision ratio')
    # Convert the exact coordinates to one common integer scale for exhaustive replay.
    from math import lcm
    den=lcm(*(x.denominator for x in z))
    z=[int(x*den) for x in z]
    w=z[:k]
    u=lambda row,S:sum(row[j] for j in S)
    ind={b:tuple(j for j in range(k) if b>>j&1) for b in B}
    W={b:u(w,ind[b]) for b in B}
    P=list(product(B,repeat=2))
    obs={(A,D):T for A,D,T in roots}
    val={}
    for d,p in enumerate(P,1):
        row=z[d*k:(d+1)*k]
        require(sum(row)*a.denominator<=a.numerator*den and
                all(0<=x<=m for x,m in zip(row,w)),('LP capacity/cap',p))
        if p in obs:
            require(all(x==(m if obs[p]>>j&1 else 0) for j,(x,m) in enumerate(zip(row,w))),
                    ('LP root',p))
        U=val[p]={b:u(row,ind[b]) for b in B}
        require(all(U[b]*g.denominator>=g.numerator*W[b] for b in p),('LP welfare',p))
    for A,D in P:
        for b in B:
            require(val[A,D][A]>=val[b,D][A] and val[A,D][D]>=val[A,b][D],
                    ('LP DSIC',A,D,b))
    return (k,n,n*n,2*n*n*(n-1))

def check_dual(rows, multipliers, expected, rhs):
    """Confirm a nonnegative Fraction combination of inequalities A x <= b."""
    require(len(rows)==len(multipliers) and all(m>=0 for m in multipliers),'dual signs')
    from collections import defaultdict
    total=defaultdict(Q)
    val=Q(0)
    for (coefs,b),m in zip(rows,multipliers):
        for j,x in coefs.items(): total[j]+=m*x
        val+=m*b
    require({j:x for j,x in total.items() if x}==expected and val==rhs,'dual identity')

def check_geometric_duals():
    """
    Chosen atoms: first report A, second report B, and their disjoint gap G.
    Root scores/amounts on G are data, not chosen primal coordinates.
    """
    for a in BUDGETS:
        # Y,Z proportional on their complementary root ballots. Choose s,t
        # at the raw upper-right corner of the (I\Y,Y) root rectangle.
        w=(a/2,(1-a)/2,a/2,(1-a)/2)  # LY, L\Y, RY, R\Y.
        y=w[0]+w[2]
        t=min(w[0],a*y)
        s=min(w[1],a*(1-y))
        z=(t,s,a*y-t,a*(1-y)-s)
        require(all(0<=b<=m for b,m in zip(z,w)) and sum(z)==a and
                z[0]+z[2]==a*y and z[1]+z[3]==a*(1-y),'raw corner')
        rows=[
            ({0:1,1:1,2:1,3:1},a),
            ({0:-1,2:-1},-y),             # DSIC for true Y at (L,Y)
            ({0:-1,1:-1},-(s+t)),         # DSIC for true L at (L,Y)
            ({0:1},w[0]),                 # overlap capacity
            ({3:-1},0),                   # nonnegativity outside L and Y
        ]
        gap=a-w[2]-s-t
        check_dual(rows[:-1],[Q(1)]*4,{3:1},gap)
        check_dual(rows,[Q(1)]*5,{},gap)
        require(gap<0,'corner Farkas RHS is not negative')
        print(f'Fixed raw corner alpha={a}: Farkas 0 <= {gap}')
        # At (C,I\D), C⊊D, the two deviation rows plus budget imply
        # x_G <= alpha - (root_D on C + root_C on I\D).
        # Verify the 3-row claim at arbitrary sample rates. Its symbolic
        # coefficients are 1-1 on C and I\D and 1 on G.
        for g in (Q(1,4), Q(1,3), Q(1,2)):
            h=a/2; j=a/3
            U=h+j
            check_dual([({0:1,1:1,2:1},a),({0:-1},-h),({1:-1},-j)],
                       [Q(1)]*3,{2:1},a-U)
            # Substitute arbitrary certified root guarantees and gap takes.
            # rC=gamma*(1-|C|), rD=gamma*|D|, so sum is gamma*(1+g).
            C=(1-g)/2; D=C+g; gamma=a
            rC=gamma*(1-C); rD=gamma*D
            c=gamma*g/4; d=gamma*g/4
            check_dual([({0:1,1:1,2:1},a),({0:-1},-(rD-d)),
                             ({1:-1},-(rC-c)),({2:-1},0)],
                       [Q(1)]*4,{},a+c+d-gamma*(1+g))
    print('Nested-cut three-row inequality and four-row infeasible geometries checked.')

def open_cert(name):
    path=HERE/'final_upper_certs'/name
    with gzip.open(path,'rt',encoding='utf-8') as f:
        return json.load(f)

def replay_sat(name, w, c, r, anonymous):
    rec=open_cert(name+'.json.gz')
    W=1<<len(w)
    T=rec['table']
    require(rec['weights']==list(w) and rec['cap']==c and
            rec['ballots']==list(range(W)),('table metadata',name))
    got=validate_table(w,c,T)
    require(got==r,('verified ratio',name,got))
    actual=all(T[a*W+b]==T[b*W+a] for a,b in product(range(W),repeat=2))
    if anonymous is not None: require(actual==anonymous,('anonymity',name))
    costs=sorted({masses(w)[s] for s in set(T)})
    print(f'{name}: SAT, ratio={got}, anonymous={actual}, costs={costs}, '
          f'{W*W} profiles and {2*W*W*(W-1)} nonidentity deviations')

def replay_rup(name,w,c,ratio,ordered=True):
    rec=open_cert(name+'.json.gz')
    require(rec['weights']==list(w) and rec['cap']==c and Q(rec['ratio'])==ratio and
            not rec['strict'] and rec['anonymous']!=ordered and
            (rec['anchor'] is None or (w==(1,)*7 and rec['anchor']==[3,60])),
            ('RUP metadata',name))
    B=rec['ballots']
    require(B in (list(range(1<<len(w))),list(range(1,1<<len(w)))),('RUP domain',name))
    anchor=tuple(rec['anchor']) if rec['anchor'] else None
    cs,_,_=sat_formula(w,c,product(B,repeat=2),ratio,anonymous=not ordered,anchor=anchor)
    np=rup(cs,rec['proof'])
    print(f'{name}: ratio >= {ratio} impossible; {len(B)**2} profiles, {np} RUP additions')

def main():
    check_geometric_duals()
    replay_sat('7-anonymous',(1,)*7,6,Q(2,3),True)
    replay_sat('7-ordered',(1,)*7,6,Q(3,5),False)
    replay_sat('w6-lower',(1,1,1,1,1,3),6,Q(1,3),None)
    replay_rup('w5-hitting-rup',(1,1,2,3,3),8,Q(1,10))
    replay_rup('w6-upper-rup',(1,1,1,1,1,3),6,Q(3,8))
    replay_rup('7-upper-rup',(1,)*7,6,Q(5,7))
    totals=[]
    grid = {
        'fixed1': (8,37,False), 'fixed2_small': (16,9,False),
        'fixed2_medium': (16,14,True), 'fixed3_small': (32,12,False),
        'fixed3_medium': (32,17,True), 'adaptive2_small': (16,9,False),
        'cross_small': (32,15,False), 'chain_small': (32,11,False),
        'nested_cross_small': (32,15,True),
    }
    for mode,(k0,n0,midpoint_only) in grid.items():
        name='lp-'+mode+'.json.gz'
        records=open_cert(name)
        matrix=[]
        for r in records:
            k,n,p,d=check_lp(r)
            require(k==k0 and n==n0 and r['mode']==mode and
                    Q(r['gamma'])==Q(r['alpha']),('LP scope or endpoint',mode))
            matrix.append((r['mode'],Q(r['alpha']),Q(r['theta'])))
            totals.append((p,d))
        theta=(Q(1,2),) if midpoint_only else (Q(1,2),Q(1,3),Q(1,4))
        expected={(mode,a,t) for a,t in product(BUDGETS,theta)}
        require(len(matrix)==len(expected) and set(matrix)==expected,('LP coverage',mode))
        print(f'{name}: {len(records)} exact endpoint witnesses')
    require(bool(totals),'missing LP certificates')
    print(f'PASS: {len(totals)} exact LP witnesses; '
          f'{sum(p for p,d in totals)} profiles and {sum(d for p,d in totals)} deviations.')

if __name__=='__main__':
    import sys
    sys.stdout.reconfigure(line_buffering=True)
    main()
