#!/usr/bin/env python3
"""Exact independent replay; no SAT solver or third-party packages required."""
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path
from random import Random
import gzip
import json

HERE = Path(__file__).resolve().parent
PC = int.bit_count
EXTRA_TABLES = ("homogeneous-9-4", "homogeneous-10-4", "homogeneous-12-4", "homogeneous-15-4", "homogeneous-9-3-small")


def need(ok, *context):
    if not ok:
        raise ValueError(context)


def data(path):
    blob = path.read_bytes()
    print(f"{path.name}: {len(blob)} bytes; sha256={sha256(blob).hexdigest()}", flush=True)
    return blob


def verify_table(f, k, cap, anon, types, label):
    n = len(types)
    values = [f[a, b] for a, b in product(types, repeat=2)]
    hits, ratio = 0, Q(1)
    for (a, b), y in zip(product(types, repeat=2), values):
        need(type(y) is int and 0 <= y < 1 << k and PC(y) <= cap, label, a, b, y)
        if anon:
            need(y == f[b, a], "anonymous", label, a, b)
        for x in (a, b):
            if x:
                score = PC(x & y)
                need(score > 0, "hitting", label, a, b, x)
                hits += 1
                ratio = min(ratio, Q(score, PC(x)))
    distinct = 0
    for side in range(2):
        for b in types:
            line = [f[b, a] if side else f[a, b] for a in types]
            menu = set(line)
            distinct += n * len(menu)
            for a, y in zip(types, line):
                score = PC(a & y)
                need(all(PC(a & z) <= score for z in menu), "DSIC", label, side, a, b)
    print(f"{label}: {n*n} profiles; {hits} hits; {2*n**3} DSIC inequalities "
          f"({distinct} after deduplication); ratio={ratio}", flush=True)
    return ratio


def projection_checks(f, k, cap, anon):
    count, profiles, comparisons = 0, 0, 0
    for support in range(1, 1 << k):
        types = [a for a in range(1 << k) if a & ~support == 0]
        n = len(types)
        g = {(a, b): f[a, b] & support for a, b in product(types, repeat=2)}
        for (a, b), y in g.items():
            need(PC(y) <= cap and (not a or a & y) and (not b or b & y),
                 "projection budget/hit", support, a, b, y)
            if anon:
                need(y == g[b, a], "projection anonymity", support, a, b)
            for r in types:
                need(PC(a & f[r, b]) == PC(a & g[r, b]) <= PC(a & y),
                     "project agent 1", support, a, b, r)
                need(PC(b & f[a, r]) == PC(b & g[a, r]) <= PC(b & y),
                     "project agent 2", support, a, b, r)
        count += 1
        profiles += n*n
        comparisons += 2*n**3
    print(f"projection replay: {count} nonempty supports, {profiles} projected "
          f"profiles, {comparisons} utility-preservation/DSIC comparisons", flush=True)


def empty_extension(f, k, cap, anon):
    # F exists on all pairs of nonempty masks. Choosing a singleton from
    # the other report suffices for both empty faces, and choose nothing at 0,0.
    g = {(a, b): (f[a, b] if a and b else ((a|b) & -(a|b)))
         for a, b in product(range(1 << k), repeat=2)}
    return verify_table(g, k, cap, anon, list(range(1 << k)), "empty-face extension")


def check_range(f, k, m):
    deck = set(f.values())
    diag = {a for a in range(1 << k) if f[a, a] == a}
    need(deck == diag, "range vs diagonal", deck ^ diag)
    need(all(z in deck for y in deck for z in range(1 << k) if z & ~y == 0),
         "not a downset")
    maximal = [sum(not any(s != t and s & t == s for t in menu) for s in menu)
               for b in range(1 << k)
               for menu in [set(f[a, b] for a in range(1 << k))]]
    triples = sum(PC(s) == m for s in deck)
    print(f"support-pruned range: {len(deck)} fixed diagonals; {triples} size-{m} outputs; "
          f"maximal singleton menus={[maximal[1<<j] for j in range(k)]}; "
          f"largest menu={max(maximal)}")


def check_hom(f, k, types):
    words = {}
    for a, b in product(types, repeat=2):
        used = [j for j in range(k) if (a|b)>>j&1]
        word = tuple(((a>>j)&1, (b>>j)&1) for j in used)
        y = f[a, b]
        need(y & ~(a|b) == 0, "order-homogeneous support")
        outcome = tuple((y >> j)&1 for j in used)
        need(words.setdefault(word, outcome) == outcome, "order word", word)
    print(f"order-homogeneous table: {len(words)} union words")


def infinite_word_template(path, max_report=3, cap=4):
    wordmap = json.loads(data(path))
    expected = set()
    for length in range(2*max_report+1):
        for w in product("123", repeat=length):
            if sum(t!="2" for t in w)<=max_report and sum(t!="1" for t in w)<=max_report:
                expected.add("".join(w))
    need(set(wordmap) == expected, "incomplete word template")
    # Nine labels suffice to embed the entire triple (A,A',B) for every
    # admissible unilateral comparison on any finite ordered ground set.
    k = 3*max_report
    types = [a for a in range(1<<k) if PC(a)<=max_report]
    f = {}
    for a,b in product(types,repeat=2):
        js = [j for j in range(k) if (a|b)>>j&1]
        key = "".join(str((a>>j&1)+2*(b>>j&1)) for j in js)
        out = wordmap[key]
        need(type(out) is int and 0 <= out < 1 << len(js), "bad positional mask",key)
        f[a,b] = sum((out>>i&1)<<j for i,j in enumerate(js))
    r = verify_table(f,k,cap,False,types,f"cap-{cap} infinite-template nine-label replay")
    need(r == Q(1,3), "template ratio")
    need(any(PC(y)==cap for y in f.values()), "template does not attain advertised cap")
    print(f"infinite size-at-most-three ballot family: {len(wordmap)} words; "
          "9 labels suffice for every comparison by order-preserving embedding")

def verify_word_menu(path, r, cap):
    wordmap = json.loads(data(path))
    expected = {"".join(w) for n in range(2*r+1)
                for w in product("123", repeat=n)
                if sum(c!="2" for c in w)<=r and sum(c!="1" for c in w)<=r}
    need(set(wordmap) == expected, "incomplete order selector", path)
    # A mark records the interleaving of a covered subset T with the fixed
    # opponent. Two witnesses with the same interleaving can be superimposed
    # by identifying T and the opponent, merging intervening ordered gaps.
    def pattern(b,t):
        return tuple((j in b,j in t) for j in sorted(set(b)|set(t)))
    seen = [set(),set()]
    cells = []
    ratio = Q(1)
    checks = hits = 0
    for w,y in wordmap.items():
        need(type(y) is int and 0<=y<1<<len(w) and PC(y)<=cap, "word cap", path,w,y)
        ballots = [tuple(j for j,c in enumerate(w) if c!=excluded)
                   for excluded in "21"]
        out = {j for j in range(len(w)) if y>>j&1}
        cells.append((ballots,out))
        for i,b in enumerate(ballots):
            if b:
                truth = len(out.intersection(b))
                need(truth>0, "word positivity", path,w,i)
                ratio=min(ratio,Q(truth,len(b)))
                hits+=1
            for d in range(2,len(out)+1):
                for t in combinations(out,d):
                    seen[i].add(pattern(ballots[1-i],t))
    for ballots,out in cells:
        for i,b in enumerate(ballots):
            truth = len(out.intersection(b))
            if b and truth<cap:
                for t in combinations(b,truth+1):
                    checks+=1
                    need(pattern(ballots[1-i],t) not in seen[i], "word DSIC",path,ballots,out,i,t)
    print(f"{path.name}: {len(cells)} words; {hits} hits; {checks} forbidden-pattern "
          f"checks; max size={max(map(PC,wordmap.values()))}; ratio={ratio}")
    return wordmap


def truncation_test(wordmap):
    # Try first-j + last-(5-j) as a report-independent truncation for each
    # agent, using the verified five-approval word rule on all eight labels.
    types = range(256)
    uncut = [tuple(j for j in range(8) if a>>j&1) for a in types]
    def apply(a,b):
        used = sorted(set(a)|set(b))
        w = "".join(str(int(j in a)+2*int(j in b)) for j in used)
        return sum((wordmap[w]>>i&1)<<j for i,j in enumerate(used))
    def trunc(a,first):
        return a if len(a)<=5 else a[:first]+(a[-(5-first):] if first<5 else ())
    clipped = [[trunc(a,p) for a in uncut] for p in range(6)]
    def deviation(f):
        for side in (0,1):
            for b in types:
                line = [f[b][a] if side else f[a][b] for a in types]
                menu = {}
                for r,y in enumerate(line):
                    menu.setdefault(y,r)
                for a,y in enumerate(line):
                    n = PC(a&y)
                    for z,r in menu.items():
                        if PC(a&z)>n:
                            return side,b,a,r,n,PC(a&z)
        return None
    example = None
    for p,q in product(range(6),repeat=2):
        f = [[apply(a,b) for b in clipped[q]] for a in clipped[p]]
        fail = deviation(f)
        need(fail is not None, "successful truncation; promote and verify",p,q)
        if (p,q)==(5,5):
            example = fail
    print(f"eight-label truncation: 36 first/last split pairs; all refuted by DSIC; "
          f"first-five pair (side,opponent,truth,deviation,utilities)={example}")

def calc_formula(k, m, lo, hi, anonymous=False, homogeneous=False):
    # Independently construct mathematical CNF in the writer's clause order.
    variables = 0
    clauses = {}
    cells, marks, words = {}, {}, {}

    def fresh():
        nonlocal variables
        variables += 1
        return variables

    def add(c):
        clauses[len(clauses)+1] = tuple(c)

    def bv(mask, bits):
        return [bits[j] for j in range(k) if mask >> j & 1]

    def cell(a, b):
        return cells[min(a, b), max(a, b)] if anonymous else cells[a, b]

    sizes = {d: [s for s in range(1 << k) if PC(s) == d] for d in range(2, m+1)}
    types = [a for a in range(1 << k) if lo <= PC(a) <= hi]
    for a, b in product(types, repeat=2):
        if anonymous and a > b:
            continue
        js = [j for j in range(k) if (a|b) >> j & 1]
        w = tuple((a>>j&1, b>>j&1) for j in js)
        known = homogeneous and w in words
        if known:
            bits = dict(zip(js, words[w]))
        else:
            bits = {j: fresh() for j in js}
            if homogeneous:
                words[w] = list(bits.values())
        cells[a, b] = bits
        if not known:
            if a:
                add(bv(a, bits))
            if b and a != b:
                add(bv(b, bits))
            for c in combinations(bv(a|b, bits), m+1):
                add(-z for z in c)

    def flag(side, b, s):
        key = side, b, s
        if key not in marks:
            marks[key] = fresh()
        return marks[key]

    for side, b, a in product(range(1 if anonymous else 2), types, types):
        bits = cell(b, a) if side else cell(a, b)
        for d, subsets in sizes.items():
            if PC(a) >= d:
                q = fresh()
                for s in subsets:
                    if s & a == s:
                        add((-flag(side, b, s), q))
                for c in combinations(bv(a, bits), PC(a)-d+1):
                    add((*c, -q))
            for s in subsets:
                if s & (a|b) == s:
                    add((*(-z for z in bv(s, bits)), flag(side, b, s)))
    return variables, clauses


def check_lrat(path, args, expected):
    nvars, db = calc_formula(*args)
    need((nvars, len(db)) == expected, "CNF dimensions", nvars, len(db))
    original = len(db)
    blob = data(path)
    raw = gzip.decompress(blob) if path.suffix == ".gz" else blob
    print(f"uncompressed proof: {len(raw)} bytes; sha256={sha256(raw).hexdigest()}")
    counts = {"additions": 0, "deletions": 0, "hints": 0}
    last = last_added = 0
    empty = False
    for line in raw.splitlines():
        if not line or line.startswith(b"c"):
            continue
        p = line.split()
        i = int(p[0])
        need(i >= last, "LRAT sequence", i)
        last = i
        if p[1] == b"d":
            ids = list(map(int, p[2:]))
            need(ids and ids[-1] == 0 and all(x in db for x in ids[:-1]), "deletion", i)
            for x in ids[:-1]:
                del db[x]
            counts["deletions"] += len(ids)-1
            continue
        need(not empty, "addition after empty", i)
        need(i > max(original, last_added) and i not in db, "addition index", i)
        last_added = i
        nums = list(map(int, p[1:]))
        cut = nums.index(0)
        clause, hints = tuple(nums[:cut]), nums[cut+1:-1]
        need(nums[-1] == 0 and bool(hints) and all(0 < x < i and x in db for x in hints),
             "non-RUP/unknown hint", i)
        assigned = {-u for u in clause}
        need(all(0 < abs(u) <= nvars and -u not in assigned for u in assigned),
             "invalid learned clause", i)
        conflict = False
        for j, h in enumerate(hints):
            c = db[h]
            need(not any(u in assigned for u in c), "hint satisfied", i, h)
            remaining = set(u for u in c if -u not in assigned)
            if not remaining:
                need(j == len(hints)-1, "early conflict", i, h)
                conflict = True
            else:
                need(len(remaining) == 1, "non-unit hint", i, h)
                assigned.update(remaining)
        need(conflict, "missing conflict", i)
        db[i] = clause
        counts["additions"] += 1
        counts["hints"] += len(hints)
        empty = not clause
    need(empty, "no checked empty clause")
    print(f"LRAT positive-hint RUP: {nvars} variables, {original} input clauses, "
          f"{counts}, empty clause {last_added}", flush=True)


def incidence_tests():
    # Vertices represent disjoint r vs r+1 profiles on a (2r+1)-set.
    # Edges represent overlap-by-one profiles; distinct reciprocal edges
    # in the ordered double copy correspond to swapped reports.
    for r in range(2, 7):
        full = (1 << (2*r+1))-1
        halves = [sum(1<<j for j in c) for c in combinations(range(2*r+1),r)]
        neighbors = {p: [q for q in halves if not p&q] for p in halves}
        for p,qs in neighbors.items():
            labels = [full^(p|q) for q in qs]
            need(len(qs) == r+1 and len(set(labels)) == r+1
                 and all(PC(x)==1 and x & (full^p) for x in labels), "incidences", r,p)
            for chosen_drop in labels:
                need(sum((full^(p|q)) == chosen_drop for q in qs)==1,
                     "one covered edge", r,p)
        vertices = len(halves)
        directed = sum(map(len,neighbors.values()))
        need(directed == (r+1)*vertices and directed > 2*vertices, "count", r)
        ordered_min = (directed-2*vertices+r-1)//r
        anon_min = (directed//2-vertices+r-1)//r
        print(f"cap {2*r} local-balance obstruction on {2*r+1} labels: "
              f"{directed} edges and {2*vertices} ordered vertices; "
              f"at least {ordered_min} ordered / {anon_min} anonymous deficient cells")

def swap_quotient_tests():
    for k in (10,11,12,15):
        pairs = [3 << (2*j) for j in range(4)]
        chosen = sum(pairs)
        swap = lambda s: ((s & 85)<<1) | ((s & 170)>>1) | (s & ~chosen)
        fixed_outputs = [s for s in range(1<<k) if swap(s)==s and PC(s)<=4]
        for y in fixed_outputs:
            z = y & chosen
            need(PC(z) == 2*sum(bool(z&t) for t in pairs) and PC(z) <= 4,
                 "pair quotient", k,y)
        print(f"swap quotient {k}:4: {len(fixed_outputs)} invariant cap-feasible "
              "outputs; projection to four pairs has cap two")

def menu_rule(k, cap, a, b):
    # Each block plus b's first accepted label is a menu option for agent 1.
    step = cap - 1
    anchor = b & -b
    menu = [(sum(1 << j for j in range(i, min(i+step, k))) | anchor)
            for i in range(0, k, step)]
    return max(menu, key=lambda s: PC(a & s)) & (a|b)


def menu_tests():
    for k in (10, 11, 12, 15):
        a, b, r = 8, 88, 80  # {3}, {3,4,6}, {4,6}
        y, z = menu_rule(k, 4, a, b), menu_rule(k, 4, a, r)
        need((y, z, PC(b&y), PC(b&z)) == (8, 24, 1, 2), "menu counterexample")
        # Exhaustively on the first seven coordinates for budget, hitting,
        # and agent 1's deviation; this test is not a full k-label search.
        ts = range(128)
        for p, q in product(ts, repeat=2):
            o = menu_rule(k, 4, p, q)
            need(PC(o)<=4 and (not p or p&o) and (not q or q&o), "menu cap/hit")
            need(all(PC(p&menu_rule(k,4,rp,q)) <= PC(p&o)
                     for rp in (0, p^127, (p|q), (q&-q))), "first-agent menu")
        print(f"block menu {k}:4: 16384 cap/hitting profiles, 65536 agent-1 comparisons; "
              "agent 2 deviation 88 -> 80 at opponent 8 gives 1 -> 2")


def canonical(pieces):
    runs = []
    for a, b in sorted(pieces):
        if a >= b:
            continue
        if runs and a <= runs[-1][1]:
            runs[-1] = (runs[-1][0], max(b, runs[-1][1]))
        else:
            runs.append((a, b))
    return tuple(runs)


def inter(x, y):
    return canonical((max(a,c), min(b,d)) for a,b in x for c,d in y)


def minus(x, y):
    for c, d in y:
        x = canonical(p for a,b in x for p in ((a,min(b,c)),(max(a,d),b)))
    return x


def mass(x):
    return sum((b-a for a,b in x), Q(0))


def prefix(x, quota):
    out = []
    for a, b in x:
        if quota <= 0:
            break
        d = min(b-a, quota)
        out.append((a, a+d))
        quota -= d
    return tuple(out)


def independent(a, b, e):
    return canonical(prefix(a,e/2)+prefix(b,e/2))


def dyadic(a, b, e):
    return canonical(piece for c,d in ((Q(0),Q(1,2)),(Q(1,2),Q(1)))
                     for p in (a,b) for piece in prefix(inter(p,((c,d),)),e/4))


def reset(a, b, e):
    common = inter(a,b)
    x = prefix(common,e)
    q = (e-mass(x))/2
    return canonical(x+prefix(minus(a,b),q)+prefix(minus(b,a),q))


def window(a, b, e):
    points = {Q(0), 1-e}
    for c,d in a+b:
        points.update(max(Q(0), min(1-e, s)) for s in (c,d,c-e,d-e))
    def score(p):
        w = ((p,p+e),)
        return mass(inter(w,a))+mass(inter(w,b)), -p
    p = max(points,key=score)
    return ((p,p+e),)


def continuum_tests():
    # 6,300 draws per condition x 4 rules x 2 budgets x 2 deviation sides.
    rng = Random(20261207)
    def sample():
        if rng.randrange(2):
            a,b = sorted(rng.sample(range(65),2))
            return ((Q(a,64),Q(b,64)),)
        a,b,c,d = sorted(rng.sample(range(65),4))
        return ((Q(a,64),Q(b,64)),(Q(c,64),Q(d,64)))
    segment = lambda a,b: ((Q(a),Q(b)),)
    for e in (Q(2,5), Q(1,3)):
        for rule in (independent,dyadic,reset,window):
            trials = [(sample(),sample(),sample(),sample()) for _ in range(6300)]
            counts = [0,0,0]  # budget/positivity/DSIC, trials are per deviation
            for a,b,ra,rb in trials:
                y = rule(a,b,e)
                ua,ub = mass(inter(a,y)),mass(inter(b,y))
                for x,r in ((a,rule(ra,b,e)),(b,rule(a,rb,e))):
                    counts[0] += mass(y)>e or mass(r)>e
                    counts[1] += not ua or not ub
                    counts[2] += mass(inter(x,r)) > mass(inter(x,y))
            if rule is window:
                a,b = segment(0,e/4), segment(1-e/4,1)
                y=rule(a,b,e)
                need(not mass(inter(a,y)) or not mass(inter(b,y)), "window example")
                example = f"positivity counterexample output={y}"
                print(f"  exact example: A={a}, B={b}, output={y}")
            else:
                t = e/4 if rule is dyadic else e/2
                c = segment(0,t)
                r = segment(t,2*t)
                a,b = canonical(c+r),c
                if rule is reset:
                    b = canonical(c+segment(2*t,3*t))
                y,z=rule(a,b,e),rule(r,b,e)
                u,v=mass(inter(a,y)),mass(inter(a,z))
                need(u < v, "continuum counterexample", e,rule.__name__,u,v)
                example=f"DSIC counterexample {u} -> {v}"
                print(f"  exact example: A={a}, B={b}, R={r}, "
                      f"truth={y}, deviation={z}")
            print(f"{rule.__name__} budget {e}: {2*len(trials)} exact trials; "
                  f"budget/positivity/DSIC violations={tuple(counts)}; {example}", flush=True)


def main():
    witness = json.loads(data(HERE / "witness-7-3-anonymous.json"))
    need(witness["cap"] == 3 and witness["weights"] == [1]*7
         and witness["mode"] == "anonymous" and len(witness["table"]) == 128**2,
         "witness format")
    base = dict(zip(product(range(128), repeat=2), witness["table"]))
    need(verify_table(base,7,3,True,range(128),"supplied 7:3") == Q(1,6), "ratio")
    g = {(a,b): y & (a|b) for (a,b),y in base.items()}
    need(verify_table(g,7,3,True,range(128),"support-pruned 7:3") == Q(1,6), "ratio")
    check_range(g,7,3)
    projection_checks(base,7,3,True)
    empty_extension(g,7,3,True)
    check_lrat(HERE / "final_small_alpha" / "cap-two-4.lrat.gz", (4,2,1,3), (1036,3138))
    for name in ("control-3-2", "control-7-3", "homogeneous-6-3",
                 "homogeneous-8-4", *EXTRA_TABLES):
        path = HERE / "final_small_alpha" / (name+".json")
        need(path.is_file(), "missing table", name)
        if path.is_file():
            d = json.loads(data(path))
            k,m,anon,types = (d[s] for s in ("k","cap","anonymous","types"))
            need(len(d["table"]) == len(types)**2, "table length", name)
            f = dict(zip(product(types, repeat=2), d["table"]))
            verify_table(f,k,m,anon,types,name)
            if name.startswith("homogeneous"):
                check_hom(f,k,types)
            if name.startswith("full"):
                need(k==8 and m==3 and types==list(range(256)), "not full", name)
    infinite_word_template(HERE / "final_small_alpha" / "word-template-3-3.json", cap=3)
    infinite_word_template(HERE / "final_small_alpha" / "word-template-3-4.json")
    verify_word_menu(HERE / "final_small_alpha" / "word-template-4-3.json",4,3)
    verify_word_menu(HERE / "final_small_alpha" / "word-template-4-4.json",4,4)
    truncation_test(verify_word_menu(HERE / "final_small_alpha" / "word-template-5-3.json",5,3))
    incidence_tests()
    swap_quotient_tests()
    menu_tests()
    continuum_tests()
    print("PASS: all delivered exact checks", flush=True)


if __name__ == "__main__":
    main()
