# Strict incentives and welfare in non-excludable cake sharing

**Results.** Both strict interpretations are impossible. For the recovered window mechanism both welfare infima are exactly zero, even on disjoint reports of fixed positive length. For **every** budget, a different rule achieves any prescribed utilitarian factor below one while retaining positive utility and weak DSIC. For egalitarian welfare the zero conclusion is not universal either: at every budget at least $2/3$, an explicit deterministic anonymous weak-DSIC mechanism has tight ratios $2/3$ (utilitarian) and $1/2$ (egalitarian). A separate adversarial bound rules out egalitarian ratio one for **every** budget in $(0,1)$, without position-obliviousness or efficiency assumptions. The supremal utilitarian factor is thus one; the optimal egalitarian factor and the existence of a positive egalitarian factor at small budgets are not resolved here.

## 1. Model and source identification

Write $I=[0,1]$, $|S|$ for Lebesgue measure, and $u_A(Y)=|A\cap Y|$. Inputs and the actual public output belong to $\mathcal U$, the nonempty finite unions of nondegenerate closed intervals in $I$. No agent is blocked from any point of the output. We use half-open intervals for arithmetic; taking closures of the **positive-length** interval components yields a canonical closed representative, not a set supplemented with isolated points. Profiles used below are in this domain after that convention.

The **working copy** of `/Users/apple/.gemini/antigravity/scratch/open-math-agents/proofs/mo-386375.lean` read for this task is a ten-line stub ending in `sorry`. The corresponding statement defines `IsU` and asserts **nonexistence** at budget $1/10000$. The actual **disproof**, not a proof of that asserted nonexistence, is present at the same path *within Git revision* `a1a4c8936f99bacf304c1a21e750f27998a2ef0a`, blob `05ac0a02c03b3391f458a84bff98c4787728a556`. Reproduce read-only from the paper workspace:

```sh
GIT_NO_LAZY_FETCH=1 git -C ../open-math-agents show a1a4c8936f99bacf304c1a21e750f27998a2ef0a:proofs/mo-386375.lean
```

That file ends in `OMA.disproof` using `CakeSharing.rule`. The analysis below reads its definitions and lemmas; it is not a new Lean kernel run. The [original question](https://mathoverflow.net/questions/386375/function-of-two-sets) says maximized, not uniquely maximized.

## 2. T3 — one attainable outcome disproves strictness

**Theorem.** Even with just one strategic agent facing a fixed report $B$, neither T3a nor T3b is possible for an admissible-output rule with budget $|f|\le e<1$.

**Proof.** Ask for the full cake and call the output $S=f(I,B)$. Now take **true type $S$**. It is admissible because the output is. Reporting $I$ gives it utility $|S|$, its absolute satiation level. Truthful reporting cannot give it *more* than $|S|$. Yet $|I\triangle S|=1-|S|\ge 1-e>0$, so this very deviation must yield strictly less than truth under **either** strict variant. Contradiction. Under weak DSIC the comparison must be an equality. No assumption on symmetry, positivity, the division of unused mass, or the dependence of later outputs on reports was used. ∎

On this particular domain T3a and T3b are in fact equivalent: if $x\in A\setminus X$, closedness of $X$ gives a neighborhood of $x$ avoiding $X$, and a nondegenerate component of $A$ containing $x$ contributes positive length there, even at an endpoint. Interchange $A,X$ for the reverse difference. Touching closed components can be merged without changing the set, not used to manufacture two types. If a different domain allowed types differing only by null sets, their utility functions would coincide and the two opposite strict IC inequalities for that pair would already contradict each other; that is not the reason for T3a here.

## 3. Both welfare benchmarks

Put $c=|A\cap B|, a=|A\setminus B|, b=|B\setminus A|, d=\min(e,c), r=e-d$. Then
$$
 U^*=2d+\min(r,a+b)=\min(e,c)+\min(e,|A\cup B|),
 \qquad E^*=d+\min(r/2,a,b).
$$
In particular **both** proposed utilitarian formulas are correct. To see optimality, fill common cake first: replacing exclusive or unvalued mass by available common mass of equal length never decreases either utility. Equivalently, for a fixed common take $h$, the best egalitarian floor is $h+\min((e-h)/2,a,b)$, nondecreasing in $h$; it is achieved by equal exclusive takes of the displayed minimum. The utilitarian exclusive take is just the smaller of remaining budget and total exclusive supply. Arbitrary required lengths can be cut by a prefix within each finite collection of intervals. Both denominators are positive, even for disjoint types. A strict budget instead of a closed one gives the same benchmark suprema by shrinking a maximizing choice.

## 4. T4 for the historical Lean rule: exactly zero for both objectives

The source sets $R=1/100000, K=2R, e=1/10000$. In the natural real-parameter rescaling take $R=e/10, K=2R$; this parameterization is mathematical, not the literal statement in the file. Window $W_n$ starts at the $n$-th rational of a chosen surjection and has width $w_n=R/2^{n+1}$, with measure restricted to $I$. Set $P=\bigcup_n W_n$. The definitions `value`, `quota`, `shared`, `gift`, `outcome` yield, for $C=A\cap B$,
$$
 v(H)=\max_n |H\cap W_n|,\quad q(C)=\max(0,(R-|C\setminus P|)/2),
 \quad u_A=\min(K,c)+\min(v(A\setminus B),q(C)).
$$
The shared term lies in $C$, each private term in its own exclusive report part; thus this is an **equality**, not just `truth_lower`. The `raw` and `closedVersion` changes are null for all the payoffs (`payoff_eq`). The maximum exists since window widths vanish; a nondegenerate interval meets some window in positive length by density of the left endpoints. For the full/full profile the two ratios are $K/e=1/5$, which is not a worst case.

**Adversary independent of window enumeration.** Fix $N$. Remove the closures of the first $N$ windows from $I$. Their total length is at most $R$. Each of the left and right halves retains at least $1/2-R>1/4$, in finitely many interval components apart from endpoints. Shrink those components slightly and cut out finite closed unions $A_N,B_N$, respectively, **each of length exactly $1/4$** and separated from each other and from the removed windows. For example, first avoid a sufficiently small open neighborhood of the finite set of component endpoints, then cut by length. Only $n\ge N$ can contribute, so $v(A_N),v(B_N)\le R/2^{N+1}$. On these disjoint inputs $q=R/2$; the welfare benchmarks are $U^*=\min(e,1/2)$, $E^*=\min(e/2,1/4)$. Consequently
$$
 0<\frac{U}{U^*}\le \frac{2w_N}{\min(e,1/2)},\qquad
 0<\frac{E}{E^*}\le \frac{w_N}{\min(e/2,1/4)}.
$$
Let $N\to\infty$. Both infima are zero; neither is attained. In particular a large total desired mass does not ensure a large best-window overlap. Arbitrary equal fixed masses strictly below $1/2-R$ also work.

**Fixed-pool obstruction, not a universal theorem.** More generally, if every disjoint-profile outcome is contained a.e. in a fixed measurable $P$ with $|I\setminus P|>0$, then both infima are zero. Split $I\setminus P$ into two positive-measure portions in separate subintervals, separated by a small gap (cut at a median of its nonatomic measure and trim). By regularity of Lebesgue measure, approximate each portion arbitrarily closely in symmetric-difference measure by a finite union of intervals in its own subinterval. Their lengths stay bounded below but their overlaps with $P$ tend to zero. Thus neither subdividing a small pool more finely nor changing the choice of a best window within that pool repairs its worst case. The proof says nothing about profiles of mechanisms without this fixed confinement.

## 5. All budgets: the supremal utilitarian approximation factor is one

**Theorem.** For every $0<e<1$ and every $0<\eta<1$ there is a deterministic, symmetric, non-blocking weak-DSIC rule with finite-interval output, strict budget $<e$, positive utility for both, and
$$U(f,A,B)\ \ge\ (1-\eta)U^*_e(A,B)\quad\text{on every profile}.$$
Consequently the supremum, over the class in the question, of its worst-case utilitarian ratios is exactly one. The upper bound is feasibility itself. This is a supremum over mechanisms, **not** a claim that an exactly utilitarian-optimal positive mechanism exists for the non-strict budget. No strict-budget mechanism can have ratio exactly one: use the full/full profile.

**Construction (a prefix scan with a common-cake reserve).** Set $k=(1-\eta)e$, choose $0<r<(e-k)/2$, and put $K=k+2r$. Use fixed dense windows as in §4, now of widths $r/2^{n+1}$ and pool $P$ of length at most $r$. Write $V(H)=\max_n|H\cap W_n|\le r/2$. In addition to $C=A\cap B$, write $J=A\cup B$, $E=A\setminus B$, $m=|C\setminus P|$. Prefix and suffix subscripts $L_t,R_t$ denote restriction to $[0,t]$ and $(t,1]$. Set
$$
 G(t)=|J_{L_t}|+|(C\setminus P)_{R_t}|,\qquad
 q(m)=\min\{r/2,\ (k+r-m)_+/2\}.
$$
Here $G(0)=m$, $G(1)=|J|$, and $G$ is continuous and nondecreasing: its increment over an interval is the measure of $J\setminus(C\setminus P)$ there. Use the following choices:

* If $c\ge K$, select length $K$ from $C$ by the spatial prefix order and stop.
* Otherwise select $t=0$ if $m>k$, and the **largest** $t$ with $G(t)\le k$ if $m\le k$. Select $J_{L_t}\cup C$. From each exclusive suffix, add a prefix of its intersection with its best window of length $\min(V(\text{exclusive suffix}),q(m))$. Fix the least maximizing window, and take the canonical closed representative of the final union.

The infinite pool occurs **only in a scalar calculation**. It is not subtracted from the physical output. All selected sets have finite interval representatives. The construction is symmetric. In the scanned case the length is at most $G(t)+r+2(r/2)\le K$. In the $m>k$, $c<K$ case the length is at most $c+2q(m)$; if $q=0$ this is below $K$, and otherwise it is at most $(m+r)+(k+r-m)=K$. If $c>0$ the common part gives both positive utility. If $c=0$, a type not served by the scanned prefix has its positive mass in the suffix; a dense window meets its interior and $q(0)=r/2>0$. Thus the representative is nonempty.

**IC proof.** Fix true $A$, opponent $B$, and an arbitrary report $X$. A true saturated profile ($c\ge K$) already receives the global upper bound $K$. A saturated deviation outputs only from $B$, so gives at most $c$; an unsaturated truthful outcome includes $C$. It remains to compare two unsaturated profiles. Attach primes to the deviating scan data, and write $s=t'$.

For a hypothetical unrestricted gift at cutoff $s$, define the truthful payoff envelope
$$H(s)=c+|E_{L_s}|+V(E_{R_s}).$$
When $s$ increases, the decrease in $V$ is between zero and the mass of $E$ just removed: each individual window intersection obeys this bound, hence so does the maximum. Consequently, for $u\le s$,
$$0\le H(s)-H(u)\le |E\cap(u,s]|\le G(s)-G(u). \tag{1}$$

At the *same* cutoff $s$, the deviator's actual payoff is at most $H(s)-L$, where $L$ is the sum of (i) the true exclusive prefix mass not reported in $X$ and (ii) the true common suffix mass outside $P$ not reported in $X$. These are genuinely lost: the prefix selects only the reported union, and outside $P$ the suffix selects only the reported common part. The exclusive suffix payoff to true $A$ is at most $V(E_{R_s})$ since it can come only from the deviator's single window. Also
$$G(s)-G'(s)\le L: \tag{2}$$
the only decreases in the two defining summands are exactly of kinds (i) and (ii); false additions can only offset decreases.

If $m\le k$, truth earns $H(t)$. A deviating cutoff $s\le t$ cannot do better by (1). If $s>t$, then $t<1$, so continuity gives $G(t)=k$. Also $s>0$ implies $G'(s)\le k$. By (1)–(2), $H(s)-L\le H(t)+G'(s)-k\le H(t)$.

If $m>k$, truth uses $t=0$ and earns $T=c+\min(V(E),q(m))$. For a deviation with $s>0$, the same calculation yields $H(s)-L\le H(0)+k-m$. This is at most $T$ because $0\le H(0)-T\le r/2-q(m)\le(m-k)/2$. Finally for $s=0$, let $h=|(C\setminus P)\setminus X|$. The common payoff is at most $c-h$ and the exclusive payoff at most $\min(V(E),q(m'))$. Since $m-m'\le h$ and $q$ is nonincreasing and $1/2$-Lipschitz, $q(m')\le q(m)+h/2$. The sum is at most $T$. These cases cover arbitrary combined additions and withdrawals, including changes of best window or saturation branch. ∎

**Approximation proof.** The outcome lies in $J$ up to endpoints and selects at least $\min(k,c)$ common mass. Its length is at least $\min(k,|J|)$: saturation gives $K>k$; $m>k$ gives $c>k$; otherwise either $t=1$ or $G(t)=k$ and all mass counted by $G(t)$ is selected. Thus $U=|Y|+|Y\cap C|\ge U_k^*$. Applying $\min(k,z)\ge(k/e)\min(e,z)$ to both terms of the benchmark proves the theorem. The fixed-pool obstruction does not apply: even on disjoint demands the prefix can allocate **outside** the pool.

**Why this does not settle egalitarian approximation.** Fix $B=[0,k]$ and a positive-length region to its right. On disjoint profiles with $A$ in that region the scan stops in the gap or at the beginning of $A$, and serves no positive mass of $A$ in the prefix. In fact, choose the free parameter $r$ also smaller than $1-e$. The right-hand interval has length $1-k$; after deleting any finite prefix of windows its remaining length is at least $1-k-r>e-k$. As in §4 take $A$ in that remainder of fixed length $e-k$, separated from $B$. Then $u_B=k$ and $0<u_A\le r/2^{N+1}$. The two optima are $e$ and $\min(k,e-k)>0$ because the union itself fits. Thus this family can have *exactly* the advertised utilitarian infimum $k/e$ and egalitarian infimum zero at the same time.

## 6. A universal adversarial upper bound for egalitarian approximation

Let $g$ be any deterministic weak-DSIC public mechanism for both agents, with budget $e$, and suppose its worst-case egalitarian ratio is $\alpha$. Then
$$
 \alpha\ \le\ \max\{2(\sqrt2-1),\ 2e/(1+e)\}\ <1.
$$
No Pareto optimality, minimum spending or spatial invariance is needed.

**Proof.** Start with complementary closed halves (their common endpoint is null). Write $Y$ for the allocation, call the less served half $A$ and the other $B$, and write $x=u_A(Y)\le z=u_B(Y)$. Both are at least $\alpha e/2$, and $|Y|=x+z$. At the second profile keep $A$ fixed and change the other true type to $B'=B\cup Y$. It can get $x+z$ by reporting $B$; hence the new allocation $Z$ satisfies $|Z\cap B'|\ge x+z$. But $|A\cap B'|=x$. At most $e-(x+z)$ of $Z$ can lie outside $B'$, giving $u_A(Z)\le e-z$. The second optimum is exactly $\min(1/2,(e+x)/2)$: use the formula of §3 with exclusive lengths $1/2-x,1/2$ and $x\le e/2$. Thus
$$
 e-\alpha e/2\ \ge\ \alpha\min(1/2,\ e(1+\alpha/2)/2).
$$
If the first term realizes the minimum, solve the linear inequality to get $2e/(1+e)$; otherwise solve $\alpha^2+4\alpha-4\le0$. This proves the bound, not its sharpness. ∎

## 7. A positive deterministic lower bound without a fixed small pool

Here is one regime where universal zero is **false**. Take $2/3\le e<1$. In each three-point fiber $t,t+1/3,t+2/3$, $0\le t<1/3$, keep two points. A local ballot is an arbitrary subset of labels $0,1,2$, not an interval. In a fiber it is equivalent to vote on **which single label to omit**. A voter's acceptable omissions form the complement $S$ of its approvals: all omissions in $S$ tie for best, all others tie for worst. This dichotomy is specific to omitting *one* label.

Use the cycle in which $i+1\pmod3$ beats $i$. With acceptable-omission ballots $S,T$:

1. If they intersect, omit the least label in their intersection.
2. If one is empty, omit the least in their union, or $0$ if both are empty.
3. Otherwise the nonempty ballots are disjoint. If both are singletons, omit the winner of their cycle contest (equal singletons already fell under 1). If one has size two, the other is $\{i\}$; omit the label beating $i$, which is in the size-two ballot.

**Local incentive proof.** Empty/full acceptable-omission types are indifferent; a size-two type always gets an acceptable omission. A singleton type $\{i\}$ wants exactly omission $i$. Against a size-two or full opponent it gets $i$ whenever the opponent contains $i$; against a size-two opponent not containing $i$, no report can produce $i$. Against the empty opponent truth obtains $i$. Against opponent $\{j\}$, the only omissions obtainable by **any** report are $j$ and the label beating $j$: this follows by checking intersection, empty, single and double disjoint ballots. Truth obtains $i$ whenever obtainable. This proves weak DSIC even for arbitrary switches of a local ballot. Symmetry is built into the cases.

**Global proof.** Integrate the pointwise inequalities in $t$; no cross-fiber deviation can help. Translated report endpoints cut the parameter interval into finitely many constant-ballot subintervals, so taking closures of selected positive-length pieces gives an actual member of $\mathcal U$, exactly symmetric, of length $2/3$. This is a deterministic rule, not a lottery or purification in expectation. A voter approving a single label never loses it (two acceptable omissions); one approving two or three retains at least half. Hence $u_A\ge |A|/2$ and likewise for $B$. This implies positivity and $E/E^*\ge1/2$. The omitted label always minimizes its approval count: choose a zero if possible, otherwise choose a label with one approval unless all have two. Thus the retained sum is at least $2/3$ of the total approval sum, giving $U/U^*\ge2/3$.

**Sharpness for this mechanism.** On a short interval of parameter values let both reports approve all three labels, and elsewhere neither approves anything. Choose its length $h>0$ so $3h<e$. All approved cake fits under the global budget; the rule retains exactly two thirds of it. For the egalitarian example use the same short interval, with ballots approving $\{0,1\}$ and $\{1,2\}$. The omitted label is either $0$ or $2$, so one voter gets $h$ against optimum $2h$. These are legal interval-union profiles. The rule uses strict budget if $e>2/3$, non-strict at equality, as permitted in T4. It spends even in unvalued fibers and does not claim Pareto optimality.

## 8. Literature boundary and unresolved optimization

Bei, Lu and Suksompong, [*Truthful Cake Sharing*, Theorem 6.2 and Definition 4.1](https://arxiv.org/pdf/2112.05632), assume **truthfulness, Pareto optimality and position-obliviousness together** for their non-blocking impossibility. Their egalitarian quantity is worst-case minimum utility **normalized by each agent's own demand length**, not the ratio to the instance's optimal *unnormalized* minimum. Merely giving every type positive utility pointwise is weaker than either uniform guarantee. The fiber example actually gives a positive normalized guarantee in its budget regime. Neither it nor the Lean window example contradicts their theorem. The [journal version, §6](https://link.springer.com/article/10.1007/s00355-023-01503-0) also distinguishes utilitarian maximization from egalitarian guarantees.

In particular, maximizing unnormalized utilitarian welfare by ordering common cake first, then singly claimed cake with a fixed spatial priority, is **not** a lower bound of one for the class in the question: on disjoint reports, the priority can fill the entire budget before reaching the other claimant. Nor does selecting the union of each agent's favorite length-$e/2$ prefix work: with both types $I$, reporting the next length-$e/2$ segment doubles one's utility under that rule.

For the unrestricted deterministic class, $\sup_g\inf U/U^*=1$ for every budget by §5. For $e\ge2/3$ the proved egalitarian range is $1/2\le\sup_g\inf E/E^*\le\max(2(\sqrt2-1),2e/(1+e))$. For $e<2/3$ the universal upper bound still holds but this analysis does not establish a positive egalitarian lower bound or a matching impossibility. Even in the high-budget regime the egalitarian bounds are not proved optimal.

## 9. Reproducible checks

From the paper workspace run `python3 -B lane3_strict_welfare/verify_bounds.py` (standard library only). The script checks the benchmarks by independent half-grid enumeration, the stub-independent arithmetic of a finite geometric-window model, the T3 satiation witness, explicit geometric tail ceilings, all local fiber deviations, and the two-profile upper-bound counting inequality. It does **not** evaluate Lean's noncomputable rational enumeration or infer a continuum theorem from sampling. The numerical adversary uses one fixed infinite sequence of dyadic midpoints: overlap is computed exactly until no later width can beat the current maximum. Section 4 applies also to the source’s arbitrary rational enumeration. Observed summary: 625 benchmark cases, full/thin/nested/alternating window ratios respectively $(1/5,1/5),(1,1),(1/3,1),(1/20,1/20)$; 512 local profile/deviation triples; 63,383 feasible upper-bound outcome pairs; 2,097,152 deviations for the buffered scan with an exact finite-window surrogate; `PASS`.
