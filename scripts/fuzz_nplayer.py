#!/usr/bin/env python3
"""Exact stress test for the T2 candidate and a finite-resolution positive control.
The candidate is NOT DSIC in general. No hidden type is used by rule().
python3 -B fuzz_nplayer.py --per-n 100000 --seed 386375
"""
import argparse, json, random
from fractions import Fraction as F
from collections import Counter
from dataclasses import dataclass

N=256; ALL=(1<<N)-1
STEP=F(1,N)
# Each atom consists of one window at its left edge plus a longer remainder.
EPS=F(3,4); CAP=F(1,64); R=CAP/2; W=R/N
L=int(CAP/STEP)
assert L*STEP==CAP and 2**5*CAP<EPS

def interval(a,b): return (1<<b)-(1<<a)
def first(a,k):
    if a.bit_count()<=k: return a
    z=0
    for _ in range(k):
        b=a&-a; z|=b; a^=b
    return z

@dataclass(frozen=True)
class Cake:
    whole:int
    windows:int
    def utility(self,a):
        return (a&self.whole).bit_count()*STEP+(a&self.windows).bit_count()*W

def rule(p, constant=False):
    cells={0:ALL}
    for j,a in enumerate(p):
        nxt={}
        for t,d in cells.items():
            if d&a: nxt[t|1<<j]=d&a
            if d&~a: nxt[t]=d&~a
        cells=nxt
    whole=windows=0
    for t,d in cells.items():
        if not t: continue
        if t & (t-1):
            whole|=first(d,L)
        else:
            i=t.bit_length()-1
            # Coarse reports cover whole atoms. d is i's exclusive region.
            m=(p[i]^d).bit_count()*(STEP-W)
            q=R/2 if constant else max(0,(R-m)/2)
            # m is an integer multiple of STEP-W. For these parameters
            # all nonzero q exceed a window. Check rather than round down.
            assert q==0 or q>=W
            if q: windows|=d&-d
    assert not (whole&windows)
    return Cake(whole,windows)

def control(p):
    union=0
    for a in p: union|=a
    return Cake(0,union)

def report(r):
    a=0
    for _ in range(r.randint(1,5)):
        l=r.randrange(N); a|=interval(l,r.randint(l+1,min(N,l+r.choice((2,8,25,75)))))
    return a

MODES=('pair_no_triple','multiplicity_at_most_two','drop_triple','drop_overlap',
       'phantom_exclusive','partial_exchange','random','all_equal','nested_or_disjoint')
def draw(r,n,k):
    p=[report(r) for _ in range(n)]; i=r.randrange(n)
    if k==0:
        # Positive 1-2 overlap; agent 3 is separated by a gap from both.
        p[0]=(p[0]&interval(0,N//2))|interval(4,12)
        p[1]=(p[1]&interval(0,N//2))|interval(6,14)
        p[2]=(p[2]&interval(N//2+2,N))|(1<<(N-1))
    elif k==1:
        p=[1<<(4*j) for j in range(n)]
        for a in range(4*n,N,4):
            for j in r.sample(range(n),r.randrange(3)): p[j]|=interval(a,a+3)
    elif k==2:
        l=r.randrange(N-3*L)
        for j in range(3): p[j]|=interval(l,l+3*L)
        i=r.randrange(3)
    elif k==7:
        p=[p[0]]*n
    elif k==8:
        p=[interval(j*N//n,(j+1)*N//n-1) for j in range(n)]
        if r.randrange(2): p[i]=ALL
    a=p[i]; seen=multi=0
    for j,b in enumerate(p):
        if j!=i: multi|=seen&b; seen|=b
    if k==2:
        x=a&~first(a&multi,L)
    elif k in (0,1,3):
        x=a&~(seen&r.getrandbits(N))
    elif k==4:
        x=a|(seen&~multi&~a&r.getrandbits(N))
    elif k in (5,7): x=(a&~report(r))|report(r)
    else: x=report(r)
    if not x or x==a:
        x=a^(1<<r.randrange(N))
        if not x: x=ALL^a
    assert x and x!=a and all(p)
    return p,i,x,not(a&multi),bool((a&~x)&seen),bool((x&~a)&seen&~multi)

def as_intervals(s):
    out=[]; k=0
    while k<N:
        if not ((s>>k)&1): k+=1; continue
        l=k
        while k<N and (s>>k)&1:k+=1
        out.append([l,k])
    return out

def demo(n):
    # Same continuous counterexample as in the proof; lengths exactly on grid.
    h=interval(0,2*L); p=[h]*3+[interval(48+5*j,50+5*j) for j in range(n-3)]
    d=[interval(L,2*L)]+p[1:]
    paid=[rule(z).utility(h) for z in (p,d)]
    assert paid==[CAP,2*CAP]
    a,b=interval(0,L//2),interval(2*L,2*L+L//2)
    p=[a,b]+[interval(48+5*j,50+5*j) for j in range(n-2)]
    g=[a|b,a|b]+p[2:]
    coalition=[[rule(z).utility(t) for t in (a,b)] for z in (p,g)]
    assert coalition==[[W,W],[CAP/2,CAP/2]]
    return dict(triple_deviation=list(map(str,paid)),coalition=[list(map(str,v)) for v in coalition])

def run(n,num,seed):
    r=random.Random(seed+n); cnt=Counter(); witnesses={}
    for it in range(num):
        k=it%len(MODES); p,i,x,res,drop,add=draw(r,n,k)
        alt=p.copy();alt[i]=x
        cnt[MODES[k]]+=1;cnt['restricted_trials']+=res
        cnt['actual_overlap_drop']+=drop;cnt['actual_phantom_exclusive']+=add
        perm=r.sample(p,n) if it%23==0 else None
        if perm: cnt['perm_checks_per_rule']+=1
        for name,fn in [('raw',lambda z:rule(z,True)),('regulated',rule),('grid_control',control)]:
            y,z=fn(p),fn(alt)
            for o,profile in ((y,p),(z,alt)):
                assert o.utility(ALL)<EPS and all(o.utility(a)>0 for a in profile)
            if perm is not None: assert fn(perm)==y
            u,v=y.utility(p[i]),z.utility(p[i])
            if v>u:
                cnt[name+'_fail']+=1
                if res: cnt[name+'_restricted_fail']+=1
                witnesses.setdefault(name,dict(true_profile=[as_intervals(a) for a in p],i=i,
                    X=as_intervals(x),truth=str(u),deviation=str(v),mode=MODES[k]))
        assert not cnt['regulated_restricted_fail'] and not cnt['grid_control_fail']
    return dict(n=n,trials=num,counts=dict(sorted(cnt.items())),first_violations=witnesses,examples=demo(n))

if __name__=='__main__':
    ap=argparse.ArgumentParser(); ap.add_argument('--per-n',type=int,default=100000)
    ap.add_argument('--seed',type=int,default=386375); a=ap.parse_args()
    print(json.dumps(dict(seed=a.seed,per_n=a.per_n,N=N,epsilon=str(EPS),reserve=str(R),
                          cap=str(CAP),window=str(W),witness_endpoints='units of 1/256')),flush=True)
    for n in (3,4,5): print(json.dumps(run(n,a.per_n,a.seed),sort_keys=True),flush=True)
