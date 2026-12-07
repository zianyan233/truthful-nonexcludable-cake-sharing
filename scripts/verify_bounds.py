#!/usr/bin/env python3
"""Exact finite checks. No dependencies, network, or file writes."""
from fractions import Fraction as F
from itertools import product

def opt(e, a, b, c):
    """a,b are exclusive masses. Outputs in length units."""
    s = min(e, c)
    r = e-s
    return 2*s+min(r,a+b), s+min(r/2,a,b)

def take(n, k):
    out = 0
    while k and n:
        i = n & -n
        out |= i
        n ^= i
        k -= 1
    return out

def cnt(s):
    return s.bit_count()

def model(a,b,windows,unit,reserve):
    # Units: one bit is an interval of measure unit. All cuts here are integral.
    c = a & b
    pool = 0
    for w in windows:
        pool |= w
    q = max(F(0),(reserve-unit*cnt(c & ~pool))/2)
    def sl(s,t):
        n = min(F(cnt(s)),t/unit)
        assert n.denominator == 1
        return take(s,int(n))
    def gift(s):
        return sl(max([s&w for w in windows],key=cnt),q)
    return sl(c,2*reserve) | gift(a & ~b) | gift(b & ~a)

def welfare(a,b,y,u):
    x,z=u*cnt(a&y),u*cnt(b&y)
    return x+z,min(x,z)

def benchmarks(a,b,u,e):
    return opt(e,u*cnt(a & ~b),u*cnt(b & ~a),u*cnt(a & b))

def fixed_window(n,r):
    # Breadth-first dyadic midpoints: a single fixed dense sequence.
    d=(n+1).bit_length()-1
    j=n+1-(1<<d)
    lo=F(2*j+1,2**(d+1))
    return lo,lo+r/2**(n+1)

def quarter(lo,hi,forbidden):
    # Null boundary contacts do not change any overlap.
    parts=[(lo,hi)]
    for x,y in forbidden:
        new=[]
        for l,h in parts:
            if l<min(x,h): new.append((l,min(x,h)))
            if max(l,y)<h: new.append((max(l,y),h))
        parts=new
    rem=F(1,4); out=[]
    for l,h in parts:
        w=min(rem,h-l)
        if w: out.append((l,l+w))
        rem-=w
    assert rem==0
    return out

def exact_value(parts,r):
    best=F(0); n=0
    while r/2**(n+1)>best:
        l,h=fixed_window(n,r)
        best=max(best,sum(max(0,min(h,b)-max(l,a)) for a,b in parts))
        n+=1
        if n>10000: raise RuntimeError("cutoff failed")
    return best

def veto(a,b):
    # Original ballots give approved labels. Each veto ballot lists acceptable losers.
    s,t=7^a,7^b
    if s&t:
        lose=(s&t)&-(s&t)
    elif not s or not t:
        w=s|t
        lose=(w&-w) if w else 1
    elif cnt(s)==2 or cnt(t)==2:
        major=s if cnt(s)==2 else t
        minor=t if major==s else s
        # i+1 beats i (mod 3).
        lose=1 << (minor.bit_length()%3)
        assert major&lose
    else:
        lose=t if t==1<<(s.bit_length()%3) else s
    return 7^lose

def buffered(a,b,n,k,r,ws):
    """Integer ticks, tested only at parameters with exact cuts (no rounding)."""
    K=k+2*r
    c=a&b; pool=0
    for w in ws: pool |= w
    if cnt(c)>=K: return take(c,K)
    m=cnt(c & ~pool); t=0
    if m<=k:
        for j in range(n+1):
            lo=(1<<j)-1
            if cnt((a|b)&lo)+cnt(c & ~pool & ~lo)<=k: t=j
            else: break
    lo=(1<<t)-1
    q2=min(r,max(0,k+r-m))
    assert q2%2==0
    def gift(h):
        return take(max([h&w&~lo for w in ws],key=cnt),q2//2)
    y=((a|b)&lo)|c|gift(a&~b)|gift(b&~a)
    assert cnt(y)<=K
    return y

def check_buffered():
    # Two ticks per coarse cell; each selected gift can cut a coarse cell in half.
    # Two reserved windows (finite surrogate, does not imply continuum positivity).
    n,k,r=14,4,4
    ws=(3,3<<8)
    types=[sum(3<<(2*i) for i in range(n//2) if v&(1<<i)) for v in range(1<<(n//2))]
    full=(1<<n)-1
    alt=sum(3<<(2*i) for i in range(0,n//2,2))
    for tag,a,b in [('full',full,full),('thin disjoint',3,3<<12),
                    ('nested',full,15),('alternating',alt,full^alt)]:
        y=buffered(a,b,n,k,r,ws)
        print(f"buffered finite surrogate {tag}: selected {cnt(y)} ticks, utilities {cnt(y&a)},{cnt(y&b)}")
    count=0
    for b in types:
        outs=[buffered(a,b,n,k,r,ws) for a in types]
        for a,y in zip(types,outs):
            assert buffered(b,a,n,k,r,ws)==y
            val=cnt(y&a)
            assert cnt(y&(a|b))+cnt(y&a&b)>=min(k,cnt(a|b))+min(k,cnt(a&b))
            for yp in outs:
                assert val>=cnt(yp&a)
                count+=1
    print(f"buffered common-first scan: {count} exact deviation comparisons, budget/symmetry/OPT_k passed")

def run():
    # Independent enumeration at half-grid: captures the half of odd leftover budgets.
    nopt=0
    for a,b,c,k in product(range(5),repeat=4):
        vals=[(2*h+x+y,h+min(x,y)) for h in range(2*c+1)
              for x in range(2*a+1) for y in range(2*b+1) if h+x+y<=2*k]
        measured=tuple(F(max(v[i] for v in vals),2) for i in (0,1))
        assert opt(F(k),F(a),F(b),F(c))==measured
        nopt+=1
    print(f"OPT vs independent half-grid enumeration: {nopt} cases")
    n=256
    u=F(1,n); e=F(5,16); reserve=e/10
    full=(1<<n)-1
    def span(i,j):
        return ((1<<(j-i))-1)<<i
    # Truncated geometric menu; not Lean's noncomputable enumeration.
    windows=[span(7,11),span(192,194),span(150,151),0]
    alt=sum(1<<i for i in range(0,n,2))
    for name,a,b in [('full',full,full),('thin disjoint',span(8,10),span(192,194)),
                      ('nested',span(0,80),span(0,16)),('alternating',alt,full^alt)]:
        y=model(a,b,windows,u,reserve)
        assert y==model(b,a,windows,u,reserve) and u*cnt(y)<e
        sw=welfare(a,b,y,u); o=benchmarks(a,b,u,e)
        assert all(0<x<=z for x,z in zip(sw,o))
        print(f"finite window model {name}: ratios",*(str(x/z) for x,z in zip(sw,o)))
    y=model(full,full,windows,u,reserve)
    z=model(y,full,windows,u,reserve)
    assert y!=full and (y&z)==y
    print(f"T3 witness: true=old outcome; truth and full misreport both yield {u*cnt(y)}")
    for N in (4,8,16,32):
        r=e/10
        prefix=[fixed_window(i,r) for i in range(N)]
        a=quarter(F(0),F(7,16),prefix); b=quarter(F(9,16),F(1),prefix)
        va,vb=(exact_value(h,r) for h in (a,b))
        ou,og=opt(e,F(1,4),F(1,4),F(0))
        w=r/2**(N+1)
        assert 0<min(va,vb)<=max(va,vb)<=w
        print(f"N={N}: fixed-menu actual util/egal {(va+vb)/ou}, {min(va,vb)/og}; ceilings {2*w/ou}, {w/og}")
    for a,b,x in product(range(8),repeat=3):
        y=veto(a,b); yy=veto(x,b)
        assert y==veto(b,a) and cnt(y)==2
        assert 2*cnt(a&y)>=cnt(a) and cnt(a&y)>=cnt(a&yy)
        v=sum(cnt(d&y) for d in (a,b))
        assert v==max(sum(cnt(d&j) for d in (a,b)) for j in (3,5,6))
    print("3-label rule: 512 profile/deviation triples; symmetry, DSIC, half share, local util OPT passed")
    # Universal upper-bound construction: all feasible first outcomes on half/half.
    # At second profile enumerate every feasible outcome compatible with B' preferring truth.
    checks=0
    full=255; a=15; b=240
    for k in range(1,8):
        for y in range(256):
            if cnt(y)>k: continue
            aa,bb=(a,b) if cnt(y&a)<=cnt(y&b) else (b,a)
            x=cnt(aa&y); z=cnt(bb&y); bp=bb|y
            assert opt(F(k),F(4-x),F(4),F(x))[1]==min(F(4),F(k+x,2))
            for yy in range(256):
                if cnt(yy)<=k and cnt(yy&bp)>=cnt(y):
                    assert cnt(yy&aa)<=k-z
                    checks+=1
    print(f"universal two-profile upper-bound constraints: {checks} outcome pairs")
    check_buffered()
    print("PASS")
if __name__=='__main__':
    run()
