# T1. An explicit deterministic polynomial-time cake-sharing mechanism

**Theorem.** For every rational $0<\varepsilon<1$, the algorithm below maps two
nonempty finite unions of closed positive-length subintervals of $[0,1]$,
given by rational endpoints, to a canonical nonempty union of such intervals
with rational endpoints. It is symmetric, spends strictly less than
$\varepsilon$, gives both agents positive utility, and is weakly
dominant-strategy incentive compatible (DSIC) without blocking. Its exact
bit complexity is polynomial in the input length. The same mathematical rule
and incentive proof apply to real endpoints and real $\varepsilon$; the
computation models for reals and rationals are distinguished below.

**Provenance.** The supplied working-tree proof and statement both contain a
`sorry` placeholder. The construction described in the task is present in
the repository history: `git show a1a4c8936f99:proofs/mo-386375.lean`
(definitions around lines 200–267, the incentive proof at 352–409, and
`OMA.disproof` at 480). The historical proof uses choice for the rational
enumeration, the maximizing index, slicing, and the interval
representatives. T1 keeps its outside-pool quota incentive argument,
but replaces that pool by a fixed dyadic tree, computes a normalized
outside-pool charge exactly, and implements the maximum, slices and
representatives deterministically. It is neither the same allocation
rule at every profile nor a new kernel-checked Lean proof. At
$\varepsilon=1/10000$ it constructs a counterexample to the working-tree
statement's **nonexistence** claim, as does the historical disproof. The
original question is [MathOverflow 386375](https://mathoverflow.net/questions/386375/function-of-two-sets).
Bei, Lu and Suksompong's [*Truthful Cake Sharing*, AAAI 2022, Theorem 6.2](https://cdn.aaai.org/ojs/20408/20408-13-24421-1-2-20220628.pdf#page=6)
rules out a positive **uniform egalitarian ratio** without blocking under
truthfulness, Pareto optimality and position obliviousness. T1 does not
claim Pareto optimality, position obliviousness, or a positive uniform ratio;
pointwise positivity is weaker.

## 1. A report-independent dyadic pool

Write $|D|$ for Lebesgue measure. Choose the least integer $K\ge0$ with
$2^{-K}\le\varepsilon/16$, and put
$$
\rho_d=2^{-K-d},\qquad p=2^{1-K}=\sum_{d\ge0}\rho_d.
$$
The pool depends on the **public budget only**, not on endpoints supplied by
either agent. A rooted binary tree starts at cell $[0,1]$. At depth $d$, a
positive-length cell $[a,b]$ has length $L=b-a$ and emits a **closed**
window $W=[u,v]$ of width $w=\rho_d L$. Recurse on each
positive-length child $[a,u]$, $[v,b]$, using bits 0 and 1 respectively.

- At even depths take $u=(a+b)/2-w/2$.
- At odd depths let $z=(a+b)/2$. If there is a rational $c\in(a,b)$ with
  reduced denominator at most $Q_d=2^{\lfloor d/4\rfloor}$, use that $c$;
  otherwise use $c=z$. All cell endpoints and $w$ are dyadic. Put
  $h=1/(4\operatorname{den}(w))$, round $c$ **down** to the mesh $h$,
  subtract $w/2$, and clamp the result to $[a,b-w]$ to obtain $u$.

In both cases $v=u+w$. At an odd node the selected $c$ is strictly between
$u$ and $v$: the rounding error is $<h\le w/4$; clamping at the left or
right cell boundary preserves strict inclusion of an interior $c$.
A child loses at least a factor 2 in length after every even-depth split and
never grows after an odd-depth split. Thus every cell at depth $d$ has
length at most $2^{-\lceil d/2\rceil}$. At odd $d$ this is strictly less
than $1/Q_d^2$; two distinct rationals with denominators at most $Q_d$
differ by at least $1/Q_d^2$. There is therefore at most one eligible $c$.

The rational search is finite and does not enumerate denominators. For
eligible $c=r/s$,
$$
|z-r/s|<L/2<1/(2Q_d^2)\le 1/(2s^2).
$$
By the classical continued-fraction criterion of Legendre, $r/s$ is a
convergent of $z$. Compute the convergents by Euclidean division of the
dyadic midpoint's numerator and denominator, stopping when the denominator
exceeds $Q_d$ or the expansion ends. Check the open cell condition exactly.
For completeness, let $p/q\in(0,1)$ be reduced, with penultimate convergent
$p'/q'$ in its canonical finite expansion. Consecutive convergents have
determinant of absolute value 1 by the continued-fraction recursion.
The other finite expansion (replace the last partial quotient $a$ by
$(a-1,1)$) has previous convergent $(p-p')/(q-q')$. Appending a complete
quotient $y>1$ to the respective expansions parametrizes
$$
\frac{yp+p'}{yq+q'} \quad\text{and}\quad \frac{yp+p-p'}{yq+q-q'}.
$$
These two intervals have $p/q$ as their common endpoint and lie on opposite
sides by the determinant identity. Their lengths are $1/[q(q+q')]$ and
$1/[q(2q-q')]$, both greater than $1/(2q^2)$. Any distinct $z$ with
$|z-p/q|<1/(2q^2)$ is therefore in one of those intervals, so its continued
fraction has the corresponding finite expansion of $p/q$ as a prefix.
Equality $z=p/q$ is immediate. This proves the criterion used here.

**Enumeration.** List the live primary records by depth, then by lexicographic
cell address; their dyadic centers and widths are $q_n=(u_n+v_n)/2$ and
$w_n=v_n-u_n$, respectively. The primary windows have the needed density property:
every positive-length interval either overlaps a window with positive
measure or contains a sufficiently deep live cell with its own window (§3). For an enumeration that
also explicitly labels **every** interior dyadic rational, interleave the
primary level $d$ with the standard dyadic level $d\ge1$,
$$
q^{\mathrm{grid}}_{d,j}=(2j+1)/2^d,\qquad 0\le j<2^{d-1}.
$$
For each grid label $q$, descend the tree until $q$ is in a closed primary
window $W=[u,v]$. This terminates by the endpoint argument in §3. Add a
positive dyadic window inside $W$ of width at most $2^{-K-d}$: centered
at $q$ if interior (choose the largest power of two at most
$\min(2^{-K-d},2(q-u),2(v-q))$); if $q$ is a boundary point, use the
one-sided subwindow of width $\min(2^{-K-d},v-u)$ attached at $q$.
Every added window is contained in a primary window, though not necessarily
one with an earlier enumeration index.
**For ties, prefer any primary window over any auxiliary window**, then use
level and within-level order. In particular the maximum and primary winner
are unchanged, regardless of the enumeration index of the containing window.
The code uses the primary records only. The endpoints 0 and 1 need no grid
labels. The defining order of the primary windows is fixed even if an
evaluation skips most records.

Let $P$ be the union of the primary windows (the auxiliary windows do
not enlarge it). Primary interiors are disjoint and windows at any given
depth have total measure at most $\rho_d$, so $|P|\le p$.
Let
$$
\Pi_d=\prod_{j<d}(1-\rho_j),\qquad
s_0=\lim_{d\to\infty}\Pi_d\ge 1-p>1/2,\qquad
\lambda(D)=\frac{|D\setminus P|}{2s_0}.
$$
The lower bound follows from $\prod (1-r_j)\ge1-\sum r_j$ on finite
prefixes. Within a depth-$d$ cell, each stage retains the same proportion
of each live child regardless of hole position, so the cell's surviving
Lebesgue measure is $L\prod_{j\ge d}(1-\rho_j)=L s_0/\Pi_d$;
closed endpoints affect neither this product nor the charge. As a result,
$$
\lambda([a,b])=L/(2\Pi_d)\quad\text{on a full depth-}d\text{ cell},\qquad
\tfrac12 |D\setminus P|\le\lambda(D)\le |D\setminus P|.
$$
The unknown infinite product cancels from every full-cell calculation. This
normalization is what permits **exact rational** quota evaluation; a numerical
approximation to the mass of a generic dense pool would not suffice.

## 2. The mechanism and the proof

For any finite interval union $S$, let
$V(S)=\max_W |S\cap W|$, and let `best(S)` choose the first primary window
attaining it. If $|S|=0$, return no window and value 0. Section 3 proves
existence and gives the finite algorithm. Let `prefix(S,z)` take length
$\min(|S|,z)$ from left to right, or return empty for $z=0$.
All intersection and difference routines work modulo finitely many endpoints:
discard point components and close positive-length pieces at output. The
final normalization sorts, merges overlapping or touching intervals, and
discards degenerate intervals. This produces exact set symmetry, not merely
symmetry up to measure zero.

$$
 t=\varepsilon/8,\qquad H=2t+p,\qquad r(C)=(t-\lambda(C))_{+}.
$$

```text
pick(S, r):
    if S has zero measure or r = 0: return empty
    (W, value) = best(S)
    return prefix(S intersect W, min(value, r))

f(epsilon, A, B):
    A, B = normalize(A), normalize(B)
    C = positive_length_components(A intersect B)
    r = max(0, epsilon/8 - charge(C))
    if r = 0: return normalize(prefix(C, H))
    E_A = pick(A minus B, r)
    E_B = pick(B minus A, r)
    return normalize(C union E_A union E_B)
```

Call $r>0$ the **small-common mode**. It puts all of $C$ in the output and
selects exclusive pieces only inside $P$, each capped at $r$. When $r=0$
the rule selects common cake only; crucially, it does **not** keep either
exclusive window active in this mode.

**Symmetry.** Swapping reports fixes $C,r,H$ and swaps the two calls to the
same deterministic pick routine. The canonical interval union is unchanged.

**Strict budget.** In small-common mode, only $C\setminus P$ contributes
outside $P$, and
$$
|C\setminus P|=2s_0\lambda(C)\le 2\lambda(C)<2t.
$$
Hence the total output has measure at most $|C\setminus P|+|P|<H$.
Common-only mode spends at most $H$, and
$H=\varepsilon/4+2^{1-K}\le3\varepsilon/8<\varepsilon$.

**Positive utility and domain.** If $|C|>0$, small-common mode includes
all of it and common-only mode includes $\min(|C|,H)>0$. If $|C|=0$,
then $r=t>0$ and each exclusive type has positive measure. Its best window
has positive overlap, so both agents get a positive-length piece. Thus the
output is nonempty, finite, and has only nondegenerate components. In all
cases its pieces lie within the union of the reports up to null boundaries.

**Weak DSIC without blocking.** Fix the first agent's true type $A$ and the
other report $B$; let $X$ be any substitute report. Put
$C=A\cap B$, $C'=X\cap B$, $S=A\setminus B$, and
$L_0=|(C\setminus C')\setminus P|$.
If the truthful output is in common-only mode with $|C|\ge H$, it gives
utility $H$, at least the total measure of *any* output.

In every remaining truthful case, its utility is
$$
|C|+\min\{V(S),r(C)\};
$$
this includes the unsaturated common-only case because $r(C)=0$.
A common-only deviation gives at most $|C|$, as its output lies in $B$.
For a small-common deviation, on the part valued by $A$ **inside** $B$
the output misses at least the mass $L_0$: those points are neither in
$C'$ nor in the pool containing the deviating exclusive selection.
Thus the inside-$B$ utility is at most $|C|-L_0$.
On the part valued by $A$ **outside** $B$, only the deviator's own
exclusive choice can contribute, and it is contained in *one window from the
same fixed pool* and has length at most $r(C')$. Its utility is at most
$\min\{V(S),r(C')\}$, even for overreports or simultaneous additions and
deletions. Finally,
$$
\lambda(C)-\lambda(C')
\le \lambda(C\setminus C')\le L_0,\qquad
r(C')\le r(C)+L_0.
$$
The latter follows because $y\mapsto(t-y)_+$ is nonincreasing and
1-Lipschitz. Capping at $V(S)$ increases the deviating outside utility
bound by at most $L_0$, which cancels the inside loss. No assigned cake
is blocked: the proof uses the measure of the *whole output* intersected
with the true type, including leakage from the other report's exclusive
window. Symmetry gives the second agent's inequality.

**Boundary cases.** If $A=B$, both differences have zero measure and the
output is exactly the whole common set or its prescribed prefix. For disjoint reports,
$C$ is empty and both exclusive choices have cap $t$. If $A\subseteq B$,
$A\setminus B$ is empty and $A$ gets positive common utility; no sentinel
window is inserted. Endpoint-only intersections are discarded, and positive
pieces that touch are merged. An endpoint exactly on a window boundary
adds zero measure, and the charge of any window boundary point is zero.
At $\lambda(C)=t$ the common-only branch is used; the proof includes
equality both there and at $|C|=H$.

## 3. Exact finite subroutines and cutoff

**Charging a prefix.** To compute `charge(C)`, sum $F(b)-F(a)$ over its
components, where $F(x)=\lambda([0,x])$. Use $F(0)=0,F(1)=1/2$ and the
following walk for other $x$.

```text
(a,b,d,Pi,acc) = (0,1,0,1,0)
repeat:
    if x = a: return acc
    if x = b: return acc + (b-a)/(2*Pi)
    (u,v) = hole(K,d,a,b)
    Pi = Pi * (1-rho[d])
    if x < u:
        b = u
    else:
        acc += (u-a)/(2*Pi)
        if x <= v: return acc
        a = v
    d += 1
```

The running $\Pi$ is the product for the current cell before the update
and for a child after it. For $x$ rational with denominator $q$, if the
walk has not stopped earlier, at the first odd depth $d\ge4\lfloor\log_2 q\rfloor$
one has $Q_d\ge q$; $x$ is either a boundary or the
unique interior rational that is targeted. Thus the walk stops after
$O(1+\log q)$ levels. This also shows that every interior rational is in
some closed primary window: a cell boundary other than 0 and 1 is a
previous hole endpoint.

**Cutoff for the window maximum.** For non-null $S$ let $\delta>0$
be the length of its widest positive-length component, and choose
$$
D=2(\lceil\log_2(1/\delta)\rceil+2),\quad
E_d=d(K+2)+d(d-1)/2,\quad
\eta=\min\{\delta/2,2^{-(E_D+K+D)}\}.
$$
By induction, endpoints of a depth-$d$ cell have dyadic denominator
exponent at most $E_d$: multiplying its length by $\rho_d$, halving,
and rounding at mesh $1/(4\operatorname{den}(w))$ increase the exponent by
at most (K+d+2). Consequently each emitted width at depth $d\le D$
is at least $2^{-(E_D+K+D)}$.

Consider the midpoint $x$ of this widest component. If a primary window
at depth $d<D$ contains $x$, its overlap with the component is at least
$\min(w,\delta/2)\ge\eta$, including when $x$ is a window boundary.
Otherwise $x$ lies in a live depth-$D$ cell of length at most
$2^{-\lceil D/2\rceil}\le\delta/4$. Its window is fully inside the
component and has width at least $\eta$. The same argument works for
half-open or open components because it only uses length. Choose
$$
N(S)=\max\{D,\lceil\log_2(1/\eta)\rceil\}.
$$
All windows at depth $>N(S)$ have width $\le2^{-K-d}<\eta$.
Auxiliary windows at grid levels $>N(S)$ obey the same bound. Thus no
later record can beat or tie the witness. In the interleaved enumeration, the
prefix through this level has at most $3\cdot2^{N(S)}-2$ records
($2^{N(S)+1}-1$ primary slots plus $2^{N(S)}-1$ grid slots); this is an
index bound, **not** the number examined by the evaluator.

```text
best(S):
    normalize positive pieces of S
    if empty: return (none, 0)
    N = cutoff(K,S)
    stack = [(root, S)]
    winner = none; value = 0
    while stack is nonempty:
        pop (cell, S restricted to cell)
        skip if the restricted S is null or depth > N
        skip if rho[depth] * cell_length < value
        W = hole(K, cell)
        score = length(S restricted to W)
        update winner on a larger score or a positive earlier tie
        if the restricted S fills the cell in measure: continue
        push each positive child together with its positive restricted S
    return (winner, value)
```

A descendant's window is no wider than its ancestor's (strictly narrower
at positive depths), because cell lengths never grow and $\rho_d$
strictly decreases. This justifies both width pruning and stopping at full
cells. Equal widths are not pruned by the global score comparison; ties are
resolved by record key, not traversal order.

## 4. Operation and bit complexity; model limits

Let $b$ bound numerator and denominator bit lengths of all rational inputs,
including the public budget, and let $m$ be the total input interval count.
Write $N$ for the largest of the two exclusive cutoff levels used
($N=0$ when neither is needed), and $D_\lambda=O(b)$ for the maximum
charge-walk depth. Here
$$
K=O(b),\qquad
N=O((1+\log(1/\delta))(K+1+\log(1/\delta)))
$$
using the smaller widest-component length of the positive exclusive sets
actually searched. Every positive elementary gap between distinct input
endpoints has length at least $2^{-2b}$; every positive difference
component spans at least one such gap. Thus $N=O(b^2)$. Very small gaps
elsewhere do not force this best-window cutoff.

Normalization uses $O(m\log m)$ comparisons, or linear merges when
already sorted. Interval intersection, subtraction, prefix and final union
use linear sweeps (the reference uses a final sort). At a single level of
a best search there are $O(m)$ visited cells: only cells partially
covered in measure have live children, and a partially covered cell
contains a component boundary in its interior. There are also only
$O(m)$ positive-length cell/component intersections on that level by
overlaying their two sorted disjoint families. Hence scoring and distribution
use $O(m)$ rational operations per level. The odd-depth rational search
uses $O(d+1)$ Euclidean steps because convergent denominators grow at
least at Fibonacci rate every two steps and stop past $2^{\lfloor d/4\rfloor}$.
There are $O(m)$ charge walks and at most two best searches, giving the
arithmetic-operation bound
$$
O\big(m\log(m+1)+m(1+D_\lambda)^2+m(1+N)^2\big).
$$
This counts each rational arithmetic operation, comparison or integer
division as one; it does not treat scanning $2^N$ windows as polynomial.

A conservative operand bit bound is
$L_*=O(mb+(1+N+D_\lambda)(K+1+N+D_\lambda))$.
All tree endpoints use at most $E_{1+\max(N,D_\lambda)}$ dyadic bits;
convergents of midpoints and their Euclidean data are of this order.
For all charge terms up to depth $j$, one common denominator is a
dyadic factor (bounded by the maximum endpoint exponent) times
$\prod_{i<j}(2^{K+i}-1)$. This follows directly from the product
formula for $\Pi_j$ and the nesting of its odd factors. Scores and final
prefixes add at most the product of the input endpoint denominators and
the budget denominator. Counts and numerators add at most logarithmic
terms absorbed by $L_*$. Using schoolbook integer division and a
conservative $O(L_*^3)$ bound for gcd and reduced rational arithmetic,
multiply the displayed operation bound by $O(L_*^3)$ for a deterministic
Turing-time upper bound. The output has $O(m)$ components. No constant
precision, fixed minimum scale or unit-cost arithmetic on huge rationals
is assumed in the bit claim.

**Not a strongly polynomial bound.** Even for $m=2$ and fixed budget,
there exist single-interval reports inside positive live cells of arbitrary
depth that avoid all shallower windows; the traversal has to descend to
reach positive overlap. No fixed finite prefix of a small pool suffices:
the closure of a finite union of those windows has measure below 1, and
its complement contains an open interval supporting a rational report.
The bit-polynomial bound uses the *implicit* tree, not a flat dyadic
enumeration: dyadic level $d$ alone may have $2^{d-1}$ labels. This is
not an impossibility result about all fixed-pool algorithms or other
mechanisms in a real-arithmetic model. A shortcut that makes new windows
available based on the submitted endpoints would not justify the DSIC
bound $V(A\setminus B)$: an underreport could then unlock a window
absent from the truthful menu. Computing a search cutoff or pruning a
fixed menu is not such a change.

**Real endpoints.** The tree, quota rule, and proof hold as mathematical
statements on arbitrary real endpoints. With exact real order/arithmetic
and access to the fixed charge CDF as a primitive, the whole rule is finite.
The best search alone needs no CDF primitive and terminates at the stated
geometric cutoff for real inputs too. The charge
CDF is uniformly approximable: after $d$ steps the remaining uncertainty
is at most the length of the current cell, hence at most
$2^{-\lceil d/2\rceil}$; it is also 1-Lipschitz, so endpoint
approximations can be propagated. A generic real endpoint can remain in
the survivor set forever, however, and an approximation oracle alone need
not decide an exact threshold equality or interval tie. The exact
polynomial-time claim is for finite rational encodings (including
finite binary/decimal endpoints), not arbitrary unspecified real
oracles. No such bit-length claim is meaningful without a representation
and an exact-comparison model.

Finally, the allocation uses positions rather than only lengths: a short
disjoint report contained in the root window can obtain its whole length,
whereas a report of the same length occupying half of a deep surviving cell
gets at most the cell's length times $\rho_d$. Take the other report disjoint
and unchanged, outside both locations, and
choose the short length below $t$. In the deep cell the ratio of utility
to the short report length is at most $2\rho_d\to0$. The unchanged other
report may itself be chosen shorter than $\varepsilon/2$, so the two reports
can both be served fully by a feasible selection for all sufficiently deep
cells in this comparison.
Thus pointwise positivity does not imply a uniform egalitarian ratio.

## 5. Empirical verification

Run from the paper-workspace root with Python 3.15.2:

```sh
python3 -B lane1_polytime/fuzz_t1.py --seed 386375 --randomized 12000 --threshold-attempts-per-scale 30 > lane1_polytime/fuzz_t1_results.txt 2>&1
```

Observed exit status: **0**. Exact captured stdout/stderr (combined):

```text
T1 exact Fraction fuzzer: seed=386375
deep-rational-narrow: 1200
disjoint-or-touch-and-false-common: 1200
drop-component: 1200
exact-charge-threshold: 3
exhaustive-grid: 59582
hide-outside-pool-common: 1200
hide-pool-common-with-exclusive: 1200
identical-or-subset: 1200
independent-nondyadic: 1200
near-charge-threshold: 5
split-equivalent: 1200
window-boundary-expand: 1200
window-boundary-shrink: 1200
total cases: 71590
PASS: normalized nonempty output, symmetry, strict budget, positive utility, weak DSIC
violations: 0
```

Each case checks both truthful and first-agent-deviation output profiles for
symmetry, strict budget and positive utility for both submitted reports. It
also checks deviations by each agent against that agent’s actual type. The
utility oracle integrates on endpoint atoms separately from the allocator.
The exhaustive domain covers every ordered triple of nonempty unions of five
equal atoms at two budgets (59,582 cases); the other 12,008 are seeded random
or targeted. See the proof, not the finite test, for the universal claims.
