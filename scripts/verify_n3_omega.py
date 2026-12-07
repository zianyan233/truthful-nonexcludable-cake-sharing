#!/usr/bin/env python3
"""Exact experiments and independent certificate checks for Omega Lane 3."""
from itertools import combinations_with_replacement, product
from pathlib import Path

ROOT = Path(__file__).resolve().parent

def ballots_for(sizes,k=6):
    return tuple(b for b in range(1<<k) if b.bit_count() in sizes)

def formula(sizes, add, mode='ordered', k=6):
    """Stream an equisatisfiable cap-(k-1) CNF; return the outcome variables."""
    ballots = ballots_for(sizes,k)
    opts = range((1<<k)-1)
    hitters = {b:frozenset(a for a in opts if not b or a&b) for b in ballots}
    score = {b:{a:(a&b).bit_count() for a in opts} for b in ballots}
    nvar = 0
    rows = []
    width = len(ballots)
    for inds in product(range(width),repeat=3):
        b,c,d = (ballots[z] for z in inds)
        allowed = sorted(hitters[b] & hitters[c] & hitters[d])
        if mode.startswith('nw'):
            allowed = [a for a in allowed if not a & ~(b|c|d)]
        if mode.endswith('sym') and inds == (0,0,0):
            # Fix canonical outcome conditional on its counts in b and outside b.
            allowed = [a for a in allowed if all(
                a&bit or not any(a&late and bool(late&b)==bool(bit&b)
                                 for late in (1<<j for j in range(k)) if late>bit)
                for bit in (1<<j for j in range(k)))]
        row = [(a,nvar+j) for j,a in enumerate(allowed,1)]
        nvar += len(row)
        rows.append(row)
        add([v for a,v in row])
    for stride in (width*width,width,1):
        for i in range(0,width**3,stride*width):
            for j in range(stride):
                lines = [rows[i+j+t*stride] for t in range(width)]
                avail = {}
                for a in sorted({a for row in lines for a,v in row}):
                    nvar += 1
                    avail[a] = nvar
                for row in lines:
                    for a,v in row:
                        add([-v,avail[a]])
                for b,row in zip(ballots,lines):
                    cap=b.bit_count()
                    if mode.startswith('nw') and cap==1:
                        continue
                    levels=range(nvar+1,nvar+cap+1)
                    nvar+=cap
                    for lo,hi in zip(levels, levels[1:]):
                        add([-hi,lo])
                    s=score[b]
                    for a,w in avail.items():
                        z=s[a]
                        if z:
                            add([-w,levels[z-1]])
                    for a,v in row:
                        z=s[a]
                        if z<cap:
                            add([-v,-levels[z]])
    return rows,nvar,ballots

# Target A: 24 equal report atoms; each atom has one 1/768 window and
# exactly 1/768 additional (smaller) dense-pool windows. Integer lengths
# are in units of 1/(12*768); even the fractional quotas below are exact.
import argparse
import gzip
import hashlib
import json
import random
from collections import Counter
from fractions import Fraction

N = 24
ALL = (1 << N) - 1
UNIT = 384
WINDOW = 12
OUTSIDE = 360
R = 576
CAP_ATOMS = 3
DEN = N * UNIT
CASES = ('global-debt', 'own-debt', 'interaction-debt', 'triple-first',
         'parallel-rescue', 'serial-rescue', 'serial-marginal', 'fixed-grid')

def require(ok, context):
    if not ok:
        raise ValueError(context)

def prefix(mask, n):
    if mask.bit_count() <= n:
        return mask
    ans = 0
    for _ in range(n):
        bit = mask & -mask
        ans |= bit
        mask ^= bit
    return ans

def igift(mask, quota):
    return mask & -mask, min(WINDOW, quota)

def outcomes(p):
    a,b,c = p
    m2 = (a&b)|(a&c)|(b&c)
    m3 = a&b&c
    union = a|b|c
    exclusive = tuple(x & ~m2 for x in p)
    cap = prefix(m2,CAP_ATOMS)
    triples = prefix(m3,CAP_ATOMS)
    tiered = triples | prefix(m2 & ~m3,CAP_ATOMS-triples.bit_count())
    total = m2.bit_count()*OUTSIDE
    third = m3.bit_count()*OUTSIDE
    own = tuple((x&m2).bit_count()*OUTSIDE for x in p)
    def gifts(quotas):
        return tuple(igift(d,q) for d,q in zip(exclusive,quotas) if d and q)
    # Min with WINDOW is inside igift. Each division is exact in these units.
    globalq = (max(0,4*R-total)//6,)*3
    ownq = tuple(max(0,R-z)//2 for z in own)
    inter = tuple(max(0,4*R-total-z-third)//12 for z in own)
    parallel = tuple(igift(x,WINDOW) for x in p if not x&cap)
    serial = []
    served = cap
    for x in p:
        if not x&served:
            gift = igift(x,WINDOW)
            serial.append(gift)
            served |= gift[0]
    marginal=[]
    used=cap
    for x in p:
        if x&~used:
            gift=igift(x&~used,WINDOW)
            marginal.append(gift)
            used|=gift[0]
    return ((cap,gifts(globalq)),(cap,gifts(ownq)),(cap,gifts(inter)),
            (tiered,gifts(inter)),(cap,parallel),(cap,tuple(serial)),(cap,tuple(marginal)),
            (0,tuple((1<<j,WINDOW) for j in range(N) if union>>j&1)))

def utility(out,a):
    whole, gifts = out
    credits = {}
    for atom,q in gifts:
        if a&atom and not whole&atom:
            credits[atom] = max(q,credits.get(atom,0))
    return (whole&a).bit_count()*UNIT+sum(credits.values())

def interval(l,h):
    return (1<<h)-(1<<l)

def typ(rng):
    p = 0
    for _ in range(rng.randint(1,4)):
        l=rng.randrange(N)
        p |= interval(l,rng.randint(l+1,min(N,l+rng.choice((2,5,11)))))
    return p

def trial(rng,mode):
    p = [typ(rng) for _ in range(3)]
    i = rng.randrange(3)
    if mode == 0:
        j = rng.randrange(N-6)
        for t in range(3):
            p[t] |= interval(j,j+6)
        x = p[i] & ~interval(j,j+3)
    elif mode == 1:
        p = [rng.randrange(1,ALL+1) for _ in p]
        x = p[i] & rng.getrandbits(N)
    elif mode == 2:
        p = [p[0],p[0],p[0]]
        x = p[i] & ~typ(rng)
    elif mode == 3:
        p = [interval(0,8),interval(0,16),interval(8,16)]
        rng.shuffle(p)
        x = p[i] & rng.getrandbits(N)
    elif mode == 4:
        j = rng.randrange(N-5)
        p = [interval(j,j+5),interval(j,j+5),1<<(N-1)]
        rng.shuffle(p)
        x = p[i] & ~interval(j+3,j+5)
    elif mode == 5:
        x = p[i] | typ(rng)
    elif mode == 6:
        x = (p[i] & ~typ(rng)) | typ(rng)
    elif mode == 7:
        p = [1<<j for j in rng.sample(range(N),3)]
        x = typ(rng)
    elif mode == 8:
        p = [rng.randrange(1,ALL+1) for _ in p]
        x = rng.randrange(1,ALL+1)
    else:
        o = p[(i+1)%3]|p[(i+2)%3]
        x = p[i] & ~(o & rng.getrandbits(N))
    if not x or x==p[i]:
        # Force a nontrivial withdrawal whenever truth has at least two atoms.
        x=p[i] & (p[i]-1)
        if not x:
            x=p[i] | (1<<((p[i].bit_length())%N))
    return tuple(p),i,x

def fuzz(n=100000,seed=170386375):
    rng=random.Random(seed)
    counts={case:[0,0,0,0] for case in CASES}
    coverage=Counter()
    first={}
    for t in range(n):
        p,i,x=trial(rng,t%10)
        q=p[:i]+(x,)+p[i+1:]
        a=p[i]
        coverage['triple']+=bool(p[0]&p[1]&p[2])
        coverage['changed_triple']+=bool(q[0]&q[1]&q[2])
        coverage['withdrawal']+=not bool(x&~a)
        coverage['triple_withdrawal']+=bool(((p[0]&p[1]&p[2])&~x)) and not (x&~a)
        coverage['permutations']+=t%23==0
        transposed=outcomes((p[1],p[2],p[0])) if t%23==0 else None
        for j,(case,y,z) in enumerate(zip(CASES,outcomes(p),outcomes(q))):
            u,v=utility(y,a),utility(z,a)
            row=counts[case]
            row[0]+=v>u
            row[1]+=any(not utility(o,b) for o,r in ((y,p),(z,q)) for b in r)
            row[2]+=any(4*utility(o,ALL)>=3*DEN for o in (y,z))
            if transposed is not None:
                proj=lambda o: (o[0],tuple(utility(o,1<<i) for i in range(N)))
                row[3]+=proj(y)!=proj(transposed[j])
            if v>u and case not in first:
                first[case]=[p,i,x,u,v]
    return dict(counts=counts,coverage=dict(coverage),first=first,trials=n,seed=seed)

def minimum_failures():
    """Minimize lexicographically (used atoms, memberships, profile, voter, lie).
    Empty gaps are irrelevant on this homogeneous grid. Exhaust all preceding
    cases, including expansions and exchanges, not just strict withdrawals.
    """
    unresolved=set(range(len(CASES)-1))
    minima={}
    for n in range(1,6):
        flags=(1<<n)-1
        types=tuple(range(1,flags+1))
        table={p:outcomes(p) for p in product(types,repeat=3)}
        pop={x:x.bit_count() for x in types}
        best={}
        for p,ys in table.items():
            union=p[0]|p[1]|p[2]
            w=sum(pop[b] for b in p)
            for i,a in enumerate(p):
                us={j:utility(ys[j],a) for j in unresolved}
                for x in types:
                    if x==a or union|x!=flags:
                        continue
                    key=(w+pop[x],p,i,x)
                    js=[j for j in unresolved if j not in best or key<best[j][0]]
                    if not js:
                        continue
                    q=p[:i]+(x,)+p[i+1:]
                    for j in js:
                        v=utility(table[q][j],a)
                        if v>us[j]:
                            best[j]=(key,[n,w+pop[x],p,i,x,us[j],v])
        for j,(_, witness) in best.items():
            minima[CASES[j]]=witness
        unresolved.difference_update(best)
        if not unresolved:
            break
    require(not unresolved, ('missing minimum', unresolved))
    return minima


def union_formula(sizes, add, k=6):
    """Keep the union if proper; at full-union rows omit exactly one label."""
    ballots = ballots_for(sizes,k)
    w = len(ballots)
    full = (1 << k) - 1
    nv = 0
    rows = []
    for a,b,c in product(ballots,repeat=3):
        row = {}
        if a|b|c == full:
            for j in range(k):
                t = 1<<j
                if t not in (a,b,c):
                    nv += 1
                    row[t] = nv
            add(list(row.values()))
        rows.append(row)
    for stride in (w*w,w,1):
        for i in range(0,w**3,stride*w):
            for j in range(stride):
                line = tuple(rows[i+j+t*stride] for t in range(w))
                if not any(line):
                    continue
                nv0 = nv
                nv += k
                for a,row in zip(ballots,line):
                    for t,v in row.items():
                        add([-v,nv0+t.bit_length()])
                        if a&t:
                            for h in range(k):
                                if not a>>h&1:
                                    add([-v,-(nv0+h+1)])
    return nv


def table_check(sizes, table):
    """Check utilities directly; no SAT implementation or symmetry assumed."""
    ballots = ballots_for(sizes)
    w = len(ballots)
    require(len(table)==w**3, ('table length',sizes))
    score = {b:[(a&b).bit_count() for a in range(64)] for b in ballots}
    lo = Fraction(1)
    for p,y in zip(product(ballots,repeat=3),table):
        require(type(y) is int and 0<=y<63 and all(not b or y&b for b in p),('cap or hit',sizes,p,y))
        for b in p:
            if not b:
                continue
            lo=min(lo,Fraction(score[b][y],b.bit_count()))
    checks = 0
    for stride in (w*w,w,1):
        for i in range(0,w**3,stride*w):
            for j in range(stride):
                line = table[i+j:i+j+stride*w:stride]
                for t,b in enumerate(ballots):
                    s=score[b]
                    u=s[line[t]]
                    for q,y in enumerate(line):
                        if t != q:
                            require(s[y]<=u,('DSIC',sizes,i,j,stride,t,q,u,s[y]))
                            checks += 1
    return len(table),checks,lo


def replay_rup(clauses, lines, maxvar):
    """LRAT hints supply an ordered list, not an assignment. Each implied
    literal is independently derived from an initial or already proven clause.
    """
    known = dict(enumerate(map(tuple,clauses),1))
    highest = len(clauses)
    steps = 0
    for line in lines:
        words = line.split()
        if words[1] == 'd':
            require(words[-1]=='0', ('invalid deletion line',line))
            for j in map(int,words[2:-1]):
                known.pop(j,None)
            continue
        ident,*body = map(int,words)
        require(ident>highest and body[-1]==0 and 0 in body[:-1], ('invalid addition',ident))
        highest=ident
        cut=body.index(0)
        cand,hints=tuple(body[:cut]),body[cut+1:-1]
        have=set(cand)
        require(len(have)==len(cand) and all(0<abs(x)<=maxvar and -x not in have for x in cand),
                ('candidate invalid',ident))
        require(all(0<j<ident and j in known for j in hints), ('invalid RUP dependencies',ident))
        truth={-x for x in cand}
        conflict=False
        for j in hints:
            unknown=0
            num=0
            for x in known[j]:
                if x in truth:
                    break
                if -x not in truth:
                    num+=1; unknown=x
            else:
                if num==0:
                    conflict=True
                    break
                if num==1:
                    truth.add(unknown)
        require(conflict, ('unit propagation did not refute negation',ident))
        steps+=1
        if not cand:
            return steps
        known[ident]=cand
    raise ValueError('missing empty clause')



def anonymous_formula(sizes,add):
    """Compressed nonwasteful ordered-mask encoding with anonymous rows."""
    bs=ballots_for(sizes)
    tuples=combinations_with_replacement
    choices=range(63)
    nv=0
    rows={}
    for p in tuples(bs,3):
        a,b,c=p
        opts=[m for m in choices if all(not d or m&d for d in p) and not m&~(a|b|c)]
        row=[(m,nv+1+j) for j,m in enumerate(opts)]
        nv+=len(row)
        rows[p]=row
        add([v for m,v in row])
    for a,b in tuples(bs,2):
        line=[rows[tuple(sorted((a,b,c)))] for c in bs]
        opts=sorted({m for row in line for m,v in row})
        avail={m:nv+1+j for j,m in enumerate(opts)}
        nv+=len(opts)
        for row in line:
            for m,v in row:
                add([-v,avail[m]])
        for c,row in zip(bs,line):
            cap=c.bit_count()
            if cap<=1:
                continue
            levs=tuple(range(nv+1,nv+1+cap))
            nv+=cap
            for lo,hi in zip(levs,levs[1:]):
                add([-hi,lo])
            for m,v in avail.items():
                u=(m&c).bit_count()
                if u:
                    add([-v,levs[u-1]])
            for m,v in row:
                u=(m&c).bit_count()
                if u<cap:
                    add([-v,-levs[u]])
    return rows,nv,bs


def emit_cnf(sizes,mode,path):
    with path.open('w+',encoding='ascii') as f:
        f.write(' '*79+'\n')
        count=0
        def add(c):
            nonlocal count
            count+=1
            f.write(' '.join(map(str,c))+' 0\n')
        if mode=='union':
            nv=union_formula(sizes,add)
        elif mode=='anon':
            _,nv,_=anonymous_formula(sizes,add)
        else:
            _,nv,_=formula(sizes,add,mode)
        f.seek(0)
        f.write(f'p cnf {nv} {count}'.ljust(79)+'\n')
    print(f'{path.resolve()}: {nv} variables, {count} clauses')


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cnf',type=Path,help='write a DIMACS formula to this path instead of checking')
    parser.add_argument('--sizes',default='12345')
    parser.add_argument('--mode',choices=['ordered','sym','nw','nw-sym','union','anon'],default='sym')
    args=parser.parse_args()
    if args.cnf:
        emit_cnf(tuple(map(int,args.sizes)),args.mode,args.cnf)
        return
    bundle=ROOT/'omega_n3_evidence.json.gz'
    with gzip.open(bundle,'rt',encoding='ascii') as f:
        data=json.load(f)
    a=fuzz()
    a['minima']=minimum_failures()
    # Normalize tuples solely for comparison against the documented JSON format.
    require(json.loads(json.dumps(a))==data['fuzz'],'fuzz/minimum replay mismatch')
    require(all(a['counts'][c][0] for c in CASES[:-1]) and not any(a['counts']['fixed-grid']),
            'expected exact counterexamples and control')
    print(f'A: {a["trials"]:,} trials per candidate/control, {len(a["minima"])} exhaustively minimized failures.',
          flush=True)
    for tag,table in sorted(data['tables'].items()):
        domain=tuple(map(int,tag))
        p,d,g=table_check(domain,table)
        if tag in ('14','135'):
            ballots=ballots_for(domain)
            values=dict(zip(product(ballots,repeat=3),table))
            require(all(values[tuple(sorted(profile))]==value for profile,value in values.items()),
                    ('claimed anonymity',tag))
        print(f'B sizes {tag}: SAT, {p:,} profiles, {d:,} strict report changes, share {g}.',flush=True)
    for tag,proof in sorted(data['union_rup'].items()):
        cnf=[]
        nv=union_formula(tuple(map(int,tag)),cnf.append)
        steps=replay_rup(cnf,proof,nv)
        print(f'B sizes {tag}, union-or-omit only: UNSAT, {steps:,} RUP additions.',flush=True)
    print(f'PASS (bundle SHA-256 {hashlib.sha256(bundle.read_bytes()).hexdigest()})')


if __name__=='__main__':
    main()
