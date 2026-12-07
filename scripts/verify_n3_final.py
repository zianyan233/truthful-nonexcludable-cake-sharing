#!/usr/bin/env python3
"""Stdlib-only regeneration and independent replay for Lane 3."""
import argparse
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import gzip
import json
import random

ROOT = Path(__file__).resolve().parent
E = ROOT / "final_n3_evidence"

def need(ok, msg):
    if not ok:
        raise ValueError(msg)

def ballots(k, domain):
    if domain in ("int", "int0"):
        return sorted(([0] if domain == "int0" else []) +
                      [(1 << r) - (1 << l) for r in range(1, k+1) for l in range(r)])
    return [b for b in range(1 << k) if str(b.bit_count()) in domain]

def subsets(x):
    s = x
    while True:
        yield s
        if not s:
            break
        s = (s-1) & x

def bits(x):
    while x:
        bit = x & -x
        yield bit.bit_length()-1
        x ^= bit

def profiles(B, mode):
    return (combinations_with_replacement(B, 3) if mode == "anon"
            else product(B, repeat=3))

def formula(k, cap, domain, mode, add, selected=None):
    """Nonwasteful binary outcome rows; any table can be made nonwasteful."""
    B = ballots(k, domain)
    allmask = (1<<k)-1
    eligible = sorted({s for b in B for s in subsets(b)
                       if 2 <= s.bit_count() <= cap})
    lies_of = {b: [s for s in eligible if s & b == s] for b in B}
    C = {s: list(bits(s)) for s in subsets(allmask)}
    size = int.bit_count
    rows = {}
    unused = 1
    sym = max(B, key=lambda b:(size(b), -b))
    for p in profiles(B, mode):
        if selected is not None and tuple(sorted(p)) not in selected:
            continue
        union = p[0] | p[1] | p[2]
        X = dict(zip(C[union], range(unused, unused+size(union))))
        rows[p] = X
        unused += len(X)
        for S in combinations(X.values(), cap+1):
            add(tuple(-v for v in S))
        for b in sorted(set(p)):
            if b:
                add(tuple(X[x] for x in C[b]))
        if p == (sym,)*3 and selected is None:
            if domain.startswith("int"):
                for a in subsets(sym):
                    rev = sum(1 << (k-1-x) for x in C[a])
                    if a > rev and 1 <= size(a) <= cap:
                        add(tuple(-v if a>>j&1 else v for j,v in X.items()))
            else:
                for i,j in zip(C[sym], C[sym][1:]):
                    add((X[i], -X[j]))
    for pos in (range(1) if mode == "anon" else range(3)):
        pairs = (combinations_with_replacement(B,2) if mode == "anon"
                 else product(B,repeat=2))
        for u,v in pairs:
            line = []
            for b in B:
                r = (u,v)
                p = r[:pos]+(b,)+r[pos:]
                line.append(rows.get(tuple(sorted(p)) if mode=="anon" else p))
            # Flag S is true if any output on this line contains all of S.
            avail = {}
            for s in eligible:
                clause = tuple(C[s])
                possibles = [X for X in line if X is not None and all(j in X for j in clause)]
                if possibles:
                    avail[s] = unused
                    unused += 1
                    for X in possibles:
                        add(tuple(-X[j] for j in clause)+(avail[s],))
            for b,X in zip(B,line):
                if X is None:
                    continue
                lev = {}
                for s in lies_of[b]:
                    if s not in avail:
                        continue
                    z = size(s)
                    if z == size(b):
                        for j in C[b]:
                            add((-avail[s], X[j]))
                    else:
                        if z not in lev:
                            lev[z] = unused
                            unused += 1
                            for omitted in combinations(C[b], size(b)-z+1):
                                add(tuple(X[j] for j in omitted)+(-lev[z],))
                        add((-avail[s], lev[z]))
    return rows, unused-1

def generate(args):
    k,cap,domain,mode,path,*selection = args
    k,cap = int(k),int(cap)
    nclauses = 0
    with open(path,"wb") as out:
        out.write(b" "*79+b"\n")
        def emit(c):
            nonlocal nclauses
            nclauses += 1
            out.write((" ".join(map(str, c))+" 0\n").encode())
        selected = {tuple(p) for p in json.loads(Path(selection[0]).read_text())} if selection else None
        rows,n = formula(k,cap,domain,mode,emit,selected)
        out.seek(0)
        out.write(f"p cnf {n} {nclauses}".encode())
    print(f"{len(rows)} rows; {n} variables; {nclauses} clauses", flush=True)

def extract(args):
    k,cap,domain,mode,path,dest = args
    k,cap = int(k),int(cap)
    positive = set()
    with open(path) as inp:
        need(any(line.strip() == "s SATISFIABLE" for line in inp), "not SAT")
        inp.seek(0)
        for line in inp:
            if line.startswith("v "):
                positive.update(int(v) for v in line.split()[1:] if int(v)>0)
    masks = []
    var = 1
    for p in profiles(ballots(k,domain), mode):
        mask = 0
        for j in bits(p[0]|p[1]|p[2]):
            if var in positive:
                mask |= 1<<j
            var += 1
        masks.append(mask)
    data = bytes(masks) if k<=8 else b"".join(m.to_bytes(2,"little") for m in masks)
    with open(dest, "wb") as out:
        out.write(gzip.compress(data,mtime=0))

def tablecheck(k,cap,domain,mode,path):
    B = ballots(k,domain)
    P = list(profiles(B,mode))
    raw = gzip.decompress(path.read_bytes())
    width = (k+7)//8
    need(len(raw)==width*len(P), f"{path}: row count")
    masks = [int.from_bytes(raw[i:i+width],"little") for i in range(0,len(raw),width)]
    table = dict(zip(P,masks))
    min_num,min_den = 1,1
    full_counts = Counter()
    for p,a in table.items():
        union = p[0]|p[1]|p[2]
        need(a & ~union == 0 and a.bit_count() <= cap, (path,p,a,"cap/nonwaste"))
        if union == (1<<k)-1:
            full_counts[a.bit_count()] += 1
        for b in p:
            if b:
                s = (a&b).bit_count()
                need(s>0, (path,p,a,"hit"))
                d = b.bit_count()
                if s*min_den < min_num*d:
                    min_num,min_den = s,d
    checks = 0
    for pos in (range(1) if mode=="anon" else range(3)):
        pairs = (combinations_with_replacement(B,2) if mode=="anon" else product(B,repeat=2))
        for u,v in pairs:
            r = (u,v)
            line = []
            for b in B:
                p = r[:pos]+(b,)+r[pos:]
                line.append(table[tuple(sorted(p)) if mode=="anon" else p])
            for b,a in zip(B,line):
                s = (a&b).bit_count()
                for o in line:
                    if (o&b).bit_count()>s:
                        raise ValueError((path,pos,u,v,b,a,o,"profitable deviation"))
                checks += len(B)-1
    return dict(rows=len(P),checks=checks,minshare=str(F(min_num,min_den)),
                full_counts={str(k):v for k,v in sorted(full_counts.items())})

def proofrows(path):
    with gzip.open(path, "rt", encoding="ascii") as inp:
        for s in inp:
            vv = list(map(int,s.split()))
            need(len(vv)>=3 and vv[-1]==0 and vv.count(0)==2, (path,"syntax"))
            sep = vv.index(0,1)
            yield vv[0],vv[1:sep],vv[sep+1:-1]

def check_rup(k,cap,domain,mode,path):
    needed = set()
    for i,c,hs in proofrows(path):
        need(hs and all(0<h<i for h in hs), (path,i,"non-RUP hint"))
        needed.update(hs)
    clauses = {}
    count = 0
    def save(c):
        nonlocal count
        count += 1
        if count in needed:
            clauses[count] = c
    rows,nvar = formula(k,cap,domain,mode,save)
    dims = (len(rows),nvar,count)
    del rows
    prev = count
    additions = 0
    ended = False
    for i,c,hs in proofrows(path):
        need(not ended and i>prev and all(0<abs(v)<=nvar for v in c),
             (path,i,"bad clause"))
        prev = i
        # Negate the addition, follow only verified positive LRAT hints.
        val = {-l for l in c}
        need(not any(-l in val for l in val), (path,i,"tautology"))
        conflict = False
        for h in hs:
            need(h in clauses,(path,i,h,"missing antecedent"))
            d = clauses[h]
            if any(l in val for l in d):
                continue
            pending = {l for l in d if -l not in val}
            need(len(pending)<=1,(path,i,h,"not unit",pending))
            if not pending:
                conflict = True
                break
            val.update(pending)
        need(conflict,(path,i,"no contradiction"))
        if i in needed:
            clauses[i] = tuple(c)
        additions += 1
        ended = not c
    need(ended,(path,"missing empty clause"))
    return dict(rows=dims[0],variables=dims[1],clauses=dims[2],rup=additions)

def greedy(p, k):
    """Select labels at jumps of maximum bipartite matching rank."""
    states,rank,out = {0},0,0
    for j in range(k):
        g = 1<<j
        can = sum(1<<i for i,b in enumerate(p) if b&g)
        states |= {s | (1<<i) for s in states for i in bits(can & ~s)}
        r = max(map(int.bit_count,states))
        if r > rank:
            out |= g
            rank = r
    return out

def matching_grid(k, save=False):
    B = ballots(k,"int0")
    pth = E / f"g{k}.table.gz"
    if save:
        width = (k+7)//8
        out = b"".join(greedy(p,k).to_bytes(width,"little") for p in profiles(B,"anon"))
        pth.write_bytes(gzip.compress(out,mtime=0))
    else:
        raw = gzip.decompress(pth.read_bytes())
        width = (k+7)//8
        for j,p in enumerate(profiles(B,"anon")):
            need(int.from_bytes(raw[width*j:width*(j+1)],"little")==greedy(p,k),
                 (k,p,"matching table mismatch"))
        return tablecheck(k,3,"int0","anon",pth)

# All geometry below uses Fraction endpoints, unions canonicalized up to null sets.
def merge(parts):
    merged = []
    for a,b in sorted(parts):
        if b<=a:
            continue
        if merged and a<=merged[-1][1]:
            merged[-1] = (merged[-1][0],max(merged[-1][1],b))
        else:
            merged.append((a,b))
    return tuple(merged)

def subtract(A,Y):
    out = []
    for l,r in A:
        for a,b in Y:
            if b<=l:
                continue
            if a>=r:
                break
            if a>l:
                out.append((l,a))
            l = min(r,b)
            if l>=r:
                break
        if l<r:
            out.append((l,r))
    return tuple(out)

def prefix(A,c,right=False):
    s = []
    for a,b in (reversed(A) if right else A):
        d = min(c,b-a)
        s.append((b-d,b) if right else (a,a+d))
        if d==c:
            break
        c -= d
    return tuple(reversed(s)) if right else tuple(s)

def length(A):
    return sum(b-a for a,b in A)

def utility(A,Y):
    return sum((min(b,r)-max(a,l) for l,r in A for a,b in Y if a<r and l<b))

def portion(one,k):
    if isinstance(one,int):
        need(one%k==0,(one,k))
        return one//k
    return one/k

def serial(p, endpoint=False, one=F(1)):
    Y = ()
    for A in (sorted(p,key=lambda a:(a[-1][1],a)) if endpoint else p):
        Y = merge(Y+prefix(subtract(A,Y),portion(one,4),right=endpoint))
    return Y

def shared_reserve(p,one=F(1)):
    shared = merge((max(l,a),min(r,b)) for A,B in combinations(p,2)
                   for l,r in A for a,b in B)
    Y = prefix(shared,portion(one,6))
    return merge(Y+tuple(s for A in p for s in prefix(subtract(A,Y),portion(one,6))))

def median_cutter(p,one=F(1)):
    m = sorted(a[0][0]+a[-1][1] for a in p)[1]
    return merge(s for a in p for s in prefix(a,portion(one,4),right=a[0][0]+a[-1][1]>m))

def reflected(p,k=4,one=F(1)):
    """Rank lift with alternate slabs reflected; not usual equal-offset local."""
    w = portion(one,k)
    cuts = {0,w}
    events = {}
    for j in range(k):
        for i,A in enumerate(p):
            for a,b in A:
                l,r = max(a,j*w),min(b,(j+1)*w)
                if l<r:
                    x,y = (((j+1)*w-r,(j+1)*w-l) if j%2
                           else (l-j*w,r-j*w))
                    cuts.update((x,y))
                    events.setdefault(x,[]).append((i,1<<j))
                    events.setdefault(y,[]).append((i,1<<j))
    ends = sorted(cuts)
    mask = [0,0,0]
    out = []
    for x,y in zip(ends,ends[1:]):
        for i,bit in events.get(x,()):
            mask[i] ^= bit
        for j in bits(greedy(mask,k)):
            out.append(((j+1)*w-y,(j+1)*w-x) if j%2 else (j*w+x,j*w+y))
    return merge(out)

CANDIDATES = {"serial-reserve":serial, "endpoint-scan":lambda p,one=F(1):serial(p,True,one),
              "shared-reserve":shared_reserve, "median-cutter":median_cutter,
              "reflected-greedy":reflected}
def fuzz(trials=125000,seed=220303):
    r = random.Random(seed)
    unit = 240
    endpoints = tuple(2*i for i in range(121))
    fractionize = lambda A: tuple((F(a,unit),F(b,unit)) for a,b in A)
    show = lambda a: str(F(a,unit))
    def interval():
        a,b = sorted(r.sample(range(121),2))
        return ((endpoints[a],endpoints[b]),)
    def union():
        return merge(s for _ in range(r.randrange(1,4)) for s in interval())
    stats = {key:[0,0,0,0] for key in CANDIDATES}
    first = {}
    coverage = Counter()
    for n in range(trials):
        is_int = n % 5 != 4
        i = r.randrange(3)
        if is_int:
            A,B,C = interval(),interval(),interval()
            p = (A,B,C)
            if n%5==1:
                p = (A,A,B)
            elif n%5==2:
                p = (A,A,A)
            if n%5==3:
                a,b = p[i][0]
                v = (a+b)//2
                x = ((a,v),) if r.randrange(2) else ((v,b),)
            else:
                x = interval()
        else:
            p = (union(),union(),union())
            x = union()
        if x==p[i]:
            x = ((0,unit),) if p[i]!=((0,unit),) else ((0,unit//2),)
        q = p[:i]+(x,)+p[i+1:]
        A = p[i]
        coverage["interval" if is_int else "union"] += 1
        coverage["withdrawal"] += not subtract(x,A)
        coverage["expansion"] += not subtract(A,x)
        coverage["triple"] += any(max(a,c,e)<min(b,d,f)
                                  for a,b in p[0] for c,d in p[1] for e,f in p[2])
        for key, rule in CANDIDATES.items():
            y,z = rule(p,one=unit),rule(q,one=unit)
            u,v = F(utility(A,y),unit),F(utility(A,z),unit)
            if n%257==0:
                py = rule(tuple(map(fractionize,p)))
                qz = rule(tuple(map(fractionize,q)))
                need((fractionize(y),fractionize(z))==(py,qz),(n,key,"scaled geometry"))
                coverage["direct_fraction_crosschecks"] += 1
            row = stats[key]
            row[0 if is_int else 1] += v>u
            row[2] += any(utility(b,s)==0 for t,s in ((p,y),(q,z)) for b in t)
            row[3] += 6*max(length(y),length(z))>=5*unit
            typ = key+("/interval" if is_int else "/union")
            if v>u and typ not in first:
                first[typ] = dict(p=[[[show(a),show(b)] for a,b in D] for D in p],
                                  i=i,x=[[show(a),show(b)] for a,b in x],u=str(u),v=str(v))
    return dict(trials=trials,seed=seed,counts=stats,coverage=dict(coverage),first=first)

def nonlocal_example():
    # Compare conventional fibers t in (0,1/8), across all four output labels.
    w = F(1,8)
    candidates = [((i*w,j*w),) for i in range(8) for j in range(i+1,9)]
    bases = tuple(w/2+F(j,4) for j in range(4))
    patches = tuple(((2*j*w,(2*j+1)*w),) for j in range(4))
    seen = {}
    for p in combinations_with_replacement(candidates,3):
        masks = tuple(sum(1<<j for j,t in enumerate(bases) if A[0][0]<t<A[0][1])
                      for A in p)
        out = reflected(p)
        for j,patch in enumerate(patches):
            y = utility(patch,out)
            key = masks,j
            if key in seen and seen[key][1]!=y:
                q,z = seen[key]
                need({y,z}=={0,w},"nonlocal example")
                return dict(masks=masks, label=j,p=[tuple(map(str,A[0])) for A in p],
                            q=[tuple(map(str,A[0])) for A in q], out=[str(y),str(z)])
            seen[key]=p,y
    raise ValueError("no nonlocal example")

def union_manipulation():
    A = ((F(0),F(1,4)),(F(1,2),F(3,4)))
    B = ((F(0),F(1,2)),)
    C = ((F(3,4),F(1)),)
    u = utility(A,reflected((A,B,C)))
    v = utility(A,reflected(((A[1],),B,C)))
    need((u,v)==(F(1,4),F(1,2)), "union counterexample")
    return [str(u),str(v)]

PROOFS = {
    "control4":(4,3,"123","ordered"),
    "a124":(6,5,"124","anon"),
    "a134":(6,5,"134","anon"),
    "a1234":(6,5,"1234","anon"),
    "a12345":(6,5,"12345","anon"),
}
SAT = {**{f"i{k}":(k,k-1,"int0","anon") for k in (4,5,6,7)},
       **{f"i{k}c3":(k,3,"int0","anon") for k in (5,6,7)}}
FINER = (8,10,12)

def verify():
    log = {}
    for key,params in PROOFS.items():
        log[key] = check_rup(*params,E/f"{key}.rup.gz")
        print(key,log[key],flush=True)
    for key,params in SAT.items():
        log[key] = tablecheck(*params,E/f"{key}.table.gz")
        print(key,log[key],flush=True)
    for k in FINER:
        key = f"g{k}"
        log[key] = matching_grid(k)
        print(key,log[key],flush=True)
    log["nonlocal"] = nonlocal_example()
    print("nonlocal",log["nonlocal"],flush=True)
    log["union_manipulation"] = union_manipulation()
    log["fuzz"] = fuzz()
    print("fuzz",log["fuzz"]["counts"],flush=True)
    record = json.loads((E/"observed.json").read_text())
    need(json.loads(json.dumps(log))==record,"replay mismatch")
    print("PASS: RUP, exhaustive tables, nonlocality witness, and 125,000 exact interval deviations")

if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--cnf", nargs="+")
    ap.add_argument("--extract", nargs=6)
    ap.add_argument("--build-finer", action="store_true")
    ap.add_argument("--fuzz", type=int)
    args = ap.parse_args()
    if args.cnf:
        generate(args.cnf)
    elif args.extract:
        extract(args.extract)
    elif args.build_finer:
        for k in FINER:
            matching_grid(k,True)
    elif args.fuzz is not None:
        print(json.dumps(fuzz(args.fuzz),indent=2))
    else:
        verify()
