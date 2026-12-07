# Unrestricted cake sharing with three or more voters

**Unrestricted T2 remains unresolved here.** The buffered spatial scan extends to arbitrary multiplicities with a proof of anonymity, strict budget and weak DSIC for every number of voters. At three voters it can give someone zero utility. A gift from each voter's unselected demand repairs positivity, but an exact withdrawal earns a second gift while preserving the first. There are also obstructions for independent cell grants, disjoint voter pools and indivisible grids.

* On the original interval domain, **even the amount allocated to a cell claimed by all but one voter cannot depend solely on the geometry of that cell**. This rules out independent cell grants of arbitrary shapes and sizes.
* Fixed disjoint pools also fail whenever a voter can change the outcome only within their own pool. The proof uses finite-interval outputs and requires no incentive assumption.
* On **four indivisible equal atoms**, three voters cannot have an anonymous, positive, weak-DSIC rule using at most three atoms. A 27-profile certificate verifies the contradiction. On the very same reports with divisible outputs, all four conditions are feasible at every positive budget.

Throughout, $I=[0,1]$, mass is Lebesgue measure, and a voter values the entire public outcome on their true set. Interval operations use canonical half-open representatives. A physical output takes the closures of its finitely many positive-length pieces. This convention gives equality of actual closed outputs under voter permutations.

## 1. A necessary condition on the actual interval domain

**Locking lemma.** Let $f$ be weakly DSIC and let $Y=f(I,\ldots,I)\in\mathcal U$. Replacing any subset of these reports by $Y$ leaves the outcome equal to $Y$.

Indeed, suppose the current outcome is $Y$ and the next voter reports $Y$ in place of $I$, producing $Z$. A voter of true type $Y$ can report $I$, so $|Y\cap Z|\ge |Y|$. A voter of true type $I$ can report $Y$, so $|Z|\le |Y|$. Thus $Z=Y$ almost everywhere. Two admissible closed outputs equal almost everywhere are equal as sets. Any point of one outside the other has a neighborhood avoiding the other and containing positive length of the first. Induction proves the claim.

**Theorem.** Fix any $i$ and write $T=[n]\setminus\{i\}$. No rule satisfying budget, positivity and DSIC can determine $|f\cap E_T|$ as a function just of the exact-support cell $E_T$, even without anonymity.

**Proof.** Use $Y$ from the lemma and put $B=\overline{I\setminus Y}$. The strict budget makes $I\setminus Y$ nonempty with positive length. Its closure is an admissible finite union, and $B\cap Y$ has measure zero. Give voter $i$ report $Y$. When every opponent reports $I$, the outcome is $Y$, so $E_T=I\setminus Y$ receives zero. When every opponent reports $B$, the exact same cell is $B\setminus Y=I\setminus Y$. Positivity for any opponent requires positive mass in this cell, because the rest of $B$ is null. ∎

In particular, replacing the equal Venn caps from the first investigation by different cap sizes, geometric tie breaks, or locally optimized selections cannot suffice while this cell's grant remains independent. The theorem specifies the two profiles across which coupling is necessary. The two-voter rule in the supplied notes allows the singleton grant to change across them.

**Disjoint-pool obstruction.** Suppose there are fixed pairwise disjoint sets $P_i$ such that changing voter $i$'s report can alter the public output only inside $P_i$, up to null sets. Even two such voters are incompatible with universal positivity, finite-interval outputs and a budget below one. To see this, fix the all-full profile and choose a closed interval $D$ of positive length in a gap of its output. Change only the first report to $D$. Positivity and the finite-interval output give a nondegenerate closed subinterval $J$ of the new selection inside $D$. Hence $J$ lies almost everywhere in $P_1$. Return to the all-full profile and change only the second report to $J$. Serving this report requires positive new mass inside $J$ from $P_2$, which is impossible. This covers arbitrary choices of fixed pools, including measurable dense pools, whenever each voter can change allocations only in their own pool.

## 2. The buffered scan with an arbitrary number of voters

Let $J=\bigcup_i A_i$ and let $C=M_2$ be the set with at least two reporters. Fix $k,r>0$ with $H=k+2r<\varepsilon$. Use a countable family of interval windows with lengths tending to zero, each of length at most $r/2$, whose union $P$ has mass at most $r$ and meets every nondegenerate interval in positive measure. For example, use the dyadic windows in the supplied notes. Write $V(D)=\max_j |D\cap W_j|$. The maximum exists by decay of window lengths. A gift of quota $q$ takes the leftmost $\min(q,V(D))$ units of $D$ in the first maximizing window.

Write $c=|C|$, $m=|C\setminus P|$, and use subscripts $L_t,R_t$ for the restrictions to the prefix up to $t$ and its complement. Define
$$
 G(t)=|J_{L_t}|+|(C\setminus P)_{R_t}|,\qquad
 q(m)=\min\{r/2,(k+r-m)_+/2\}.
$$

1. If $c\ge H$, take the leftmost $H$ units of $C$ and stop.
2. Otherwise let $t=0$ when $m>k$, and use the largest $t$ with $G(t)\le k$ when $m\le k$. Take $J_{L_t}\cup C$. For each voter, add one gift of quota $q(m)$ from their **exclusively claimed suffix**.

This is the direct extension of Section 5 of the supplied two-voter note. $G$ is continuous and nondecreasing since its increment is the intervening mass of $J\setminus(C\setminus P)$. Each physical selection uses a finite interval union. The rule produces a nonempty output since at least one report has positive measure, and with $C$ null either the scan serves the union or a suffix gift is positive. It is anonymous.

**Budget.** The outcome has mass at most $H$, uniformly in $n$. In the scanned branch the prefix and the outside-pool shared suffix cost $G(t)\le k$. All remaining cake is inside the *same* $P$, costing at most $r$ in total. When $m>k$ and $q(m)>0$, the uncapped outcome is contained in $(C\setminus P)\cup P$, of mass at most $m+r<k+2r$. When $q=0$ only $c<H$ is taken. Saturation uses exactly $H$.

**DSIC.** Fix a true type $A$, fixed opponents and a deviation $X$. Primes indicate the changed profile. Put $E=A\setminus\bigcup_{j\ne i} A_j$ and $d=|A\cap C|$. A withdrawal can remove a point from $C$ only where that voter and exactly one opponent claimed it. A false addition cannot create a new shared point *in* $A$.

First handle saturation.

* If truth is unsaturated and the deviation saturates, its payoff is at most $d$, all of which truth received.
* If truth saturates, write $U$ for its selected $H$-prefix of $C$. In an unsaturated deviation every point of $U\setminus A$ stays shared and is selected. Since the changed outcome has mass at most $H$, its true payoff is at most $H-|U\setminus A|=|A\cap U|$.
* If both saturate, membership in $C$ on $A$ can only decrease and membership outside $A$ can only increase on deviating. In the fixed left-to-right ordering a new true point entering the length-$H$ prefix could improve payoff only if an old false point left it. That false point remains eligible and precedes the new true point, which was already eligible at truth. These two events are incompatible, up to null endpoints.

Now suppose both profiles are unsaturated. At a hypothetical cutoff $s$ use the envelope
$$
 F(s)=d+|E_{L_s}|+V(E_{R_s}).
$$
For $u\le s$, removing an intervening part of $E$ reduces the best-window value by at most the mass removed. Hence
$$
 0\le F(s)-F(u)\le |E\cap(u,s]|\le G(s)-G(u).
$$
At the changed cutoff $s=t'$, let $L$ be the sum of the hidden true exclusive prefix mass and the mass of $((C\setminus C')\setminus P)_{R_s}$. Both are lost to the deviator. Outside the pool, the suffix selects only changed shared points. The true exclusive suffix can obtain cake only from the deviator's one window. Consequently the changed payoff is at most $F(s)-L$. Also $G(s)-G'(s)\le L$, by comparing its union-prefix and outside-pool shared-suffix terms separately. This comparison counts only *actual losses of shared status*, even if many hidden points still have two opponents.

If $m\le k$, truth earns $F(t)$. For $s\le t$ use monotonicity. For $s>t$, continuity gives $G(t)=k$, and $s>0$ implies $G'(s)\le k$. Combining the inequalities gives $F(s)-L\le F(t)+G'(s)-k\le F(t)$.

If $m>k$, truth earns $T=d+\min(V(E),q(m))$. For $s>0$ the same bounds with $u=0$ give $F(s)-L\le F(0)+k-m\le T$, since $F(0)-T\le r/2-q(m)\le(m-k)/2$. For $s=0$ put $h=|(C\setminus C')\setminus P|$. The changed payoff is at most
$$
 d-h+\min(V(E),q(m')).
$$
We have $m-m'\le h$, and the quota is nonincreasing and $1/2$-Lipschitz. Thus $q(m')\le q(m)+h/2$, proving the bound $T$ in the final case. ∎

**Positivity boundary.** With two voters, a positive shared prefix benefits both. If there is no shared mass, a voter missed by the scan has a positive exclusive suffix and a positive quota. At $n\ge3$, put two voters on a left interval of length $H$ and a third on a disjoint right interval, duplicating the left report for extra voters. Saturation selects only the left interval. Thus this generalization retains exactly three of the four requested properties.

## 3. Other candidates and interval counterexamples

For the experiments $K=1/8=2r$, $r=1/16$, $\varepsilon=3/4$. The buffered scan uses $k=K$, $H=1/4$. Let $U$ now denote the $K$-prefix of $M_2$. In the following table an unregulated gift takes the full best-window intersection. All properties refer to the original interval domain at these parameters for $n=3,4,5$, except the explicitly grid-aligned control.

| Rule | Public selection | Anonymous | Strict budget | Positive for all | Weak DSIC |
|---|---|---|---|---|---|
| Global | $U$, plus a gift from each exclusive cell | Yes | Yes | No | No |
| Regulated | Global with quota $(r-\lvert (A_i\cap M_2)\setminus P\rvert)_+/2$ | Yes | Yes | No | No |
| Residual | $U$, plus a gift from each $A_i\setminus U$ | Yes | Yes | Yes | No |
| Pivotal | Residual with quota $(r-\lvert (A_i\cap(M_2\setminus M_3))\setminus P\rvert)_+/2$ | Yes | Yes | No | No |
| Thresholds | Union of the $K$-prefixes of every $M_j$, $2\le j\le n$, plus exclusive gifts | Yes | Yes | No | No |
| Multiplicity | One $K$-prefix of the claimed union in descending multiplicity, then spatial order | Yes | Yes | No | Yes |
| Charged | In multiplicity order, take cake while every supporter can pay its length from their own $K$ | Yes | Yes | No | No |
| Buffered | Section 2 | Yes | Yes | No | Yes |
| Dedicated bands | Each labelled voter chooses their favorite $K$ units in their own fixed band, filling unused capacity from the left | No | Yes | No | Yes |
| Grid control | The fixed distinguished window of each claimed grid atom | Yes | Yes | Yes on grid | Yes on grid |

For the charged rule, skip the rest of a constant-support piece when any supporter runs out of credit. For bands, ties among claimed points also use spatial order. A band smaller than $K$ is taken whole. An output from one of the first five rules costs at most $(n-1)K+|P|$, since every gift lies in $P$. The charged and band rules cost at most $nK$. These bounds are strictly below the experimental budget. For larger $n$ these parameters can be scaled before applying those bounds.

The multiplicity rule is DSIC by a rank comparison. If truth used less than $K$, it already served every true point. Otherwise a strict gain needs both a gained true point and a lost false point, each from a set of positive mass. The false point had priority over the true point at truth. Deviating can only lower the true point's score and raise the false point's score, leaving spatial ties fixed. This contradicts the changed prefix. In dedicated bands each voter already maximizes their own utility on the only band they can change. For a concrete failure, take all other reports full and give the voter a short interval beyond the $K$-prefix in a different band. They receive zero. Swapping them with that band's owner changes the allocation. The experimental bands start at $\lfloor 24i/n\rfloor/24$, $0\le i<n$, and all have length greater than $K$.

**Rational witnesses.** Divide $I$ into 24 equal atoms numbered from zero. Let $L$ comprise atoms 0–2, $R$ atoms 3–5, $D$ atom 6 and $R_0$ atom 3. Write $w=1/768$ for one distinguished window. All the withdrawals below are legal closed-interval reports after canonicalization. Each is checked separately at $n=3,4,5$.

* **Global.** Two voters report $L\cup R$, all others $D$. The first reports only $L$. The common prefix remains $L$, and the second voter's newly exclusive gift in $R$ is public. The first gains $K\to K+w$.
* **Regulated.** One reports $L\cup D$, all others $L$. Reporting just $D$ leaves $M_2=L$ unchanged and unlocks a gift in $D$. The initial outside-pool mass of $L$ exceeds $r$. The gain is $K\to K+w$.
* **Residual and pivotal.** Everyone reports $L\cup R$. The prefix is $L$ and all residual gifts coincide in $R_0$. One voter hides $R_0$. The other gifts stay, while that voter takes a second window in atom 4. There is no pivotal overlap on their changed report. The gain is $K+w\to K+2w$. Residual ensures positivity because any voter missed by $U$ has a nondegenerate interval in their residual demand.
* **Thresholds.** Everyone reports $L\cup R$, and all threshold prefixes coincide in $L$. One voter reports $R$. The $M_2$ prefix stays in $L$, while the $M_n$ prefix moves to $R$. Payoff doubles from $K$ to $2K$.
* **Charged.** The first voter reports $L\cup R$, one opponent $R$, all remaining opponents $L$. At truth $L$ spends the first voter's credit and prevents the purchase of $R$. Reporting $R$ makes the two regions payable from disjoint groups of accounts. Payoff doubles from $K$ to $2K$.

For a common **positivity** witness, give the first voter $R$, one opponent $L\cup R$, and every remaining opponent $L$. Global, regulated, pivotal, thresholds, multiplicity and charged all give the first voter zero. Both reporters of $R$ have at least $|R\setminus P|>r$ pivotal mass there. In the charged scan the opponent covering both halves spends their credit on $L$. The buffered example uses its own saturation threshold as in Section 2.

## 4. A finite obstruction at a budget that can serve every profile

Take four equally valuable **indivisible** atoms, three voters and any nonempty subset as a type. Allow any subset of at most three atoms as the outcome. Serving every profile is feasible by picking one atom per voter. Nevertheless, no deterministic rule on this domain satisfies anonymity, positivity and weak DSIC together.

Here is a finite proof by exhaustive elimination. Encode subsets by masks 1 through 15. Anonymity identifies a profile with its sorted triple. For each of the following 27 triples initialize its possible outcomes to **all** masks $y=1,\ldots,14$ that intersect every report. This includes outputs smaller than three and permits spending on unclaimed atoms.

```
(1,2,4)   (1,2,8)    (1,4,11)   (1,4,14)   (1,6,14)   (1,7,8)
(1,7,11)  (1,8,14)   (1,10,14)  (1,12,14)  (2,4,11)   (2,4,13)
(2,5,13)  (2,7,8)    (2,7,11)   (2,8,13)   (2,9,13)   (2,12,13)
(4,9,11)  (4,10,11)  (5,7,8)    (5,7,13)   (6,7,8)    (6,7,14)
(9,11,13) (10,11,14) (12,13,14)
```

Join profiles $p,q$ differing by one report $a\to b$ with the other two held fixed. There are 60 edges. Write $v_a(y)=\operatorname{popcount}(a\mathbin{\&}y)$. On each edge keep only pairs of remaining outcomes $(y,z)$ satisfying both
$$
 v_a(y)\ge v_a(z),\qquad v_b(z)\ge v_b(y).
$$
Replace each endpoint's domain by its projection of these pairs and repeat until stable. A valid rule's pair survives every projection. At the first branch the profile $(1,4,11)$ has exactly outcomes 7 and 13. Fixing either outcome and repeating elimination yields the same contradiction. The edge $(2,7,8)\leftrightarrow(2,7,11)$ is left with outcomes 11 and 7 respectively. Type 11 gets two atoms at truth and three on reporting 8. Both branches fail. The included `check_obstruction()` executes the entire certificate, including discovery of the branch, using only Python integers. No assumption of symmetry between atom labels is used.

**Consequence for every $n\ge3$.** With $n+1$ indivisible atoms and capacity $n$, add $n-3$ voters with distinct singleton demands on new atoms to the four-atom game. Positivity forces those atoms into every outcome. Restriction to the original four gives an anonymous positive DSIC rule of capacity at most three for the original voters, contradicting the certificate. Thus all $n+1$ seats are necessary in this finite game, and selecting them all is sufficient.

The optional full-domain SAT check assigns one possible outcome to every anonymous profile. For each fixed opponents' profile, true type and integer threshold $h$, an attainable utility of at least $h$ at any different report requires the truthful outcome to reach $h$. This is equivalent to all unilateral DSIC comparisons. The log also gives the full SAT results for other small grids, including infeasibility at three voters, five atoms and capacity four.

**Why divisibility matters.** On any fixed finite grid choose a fixed positive-length subinterval inside each atom with total length below the budget. Select the union of the chosen subintervals in claimed atoms. Each truthful voter gets their entire desired mass in the fixed menu, so every deviation is weakly worse. The verification on four atoms covers all 3,375 ordered three-voter profiles and 151,875 deviation comparisons. More generally, *any finite collection of interval reports* induces a finite endpoint partition and admits this construction for those types. An unconditional contradiction for unrestricted T2 cannot consist solely of a fixed finite list of interval types with unrestricted cuts. The locking argument in Section 1 instead uses a type that depends on the mechanism's own output.

## 5. Exact experiment

Each of the ten rules received 100,000 unilateral trials **per** $n$, sharing the same profiles and deviations across rules. Entries are **DSIC failures / positivity failures**. Positivity and budget were tested on both the original and changed profiles. DSIC always scores both outcomes on the original type.

| Rule | $n=3$ | $n=4$ | $n=5$ |
|---|---:|---:|---:|
| Global | 14,727 / 15,488 | 18,899 / 32,887 | 20,067 / 47,975 |
| Regulated | 1,393 / 26,969 | 1,770 / 50,895 | 1,833 / 64,047 |
| Residual | 7,509 / 0 | 9,076 / 0 | 10,140 / 0 |
| Pivotal | 4,018 / 19,718 | 7,009 / 34,415 | 9,349 / 37,867 |
| Thresholds | 10,303 / 7,710 | 12,689 / 14,684 | 14,009 / 20,632 |
| Multiplicity | 0 / 35,105 | 0 / 47,987 | 0 / 55,900 |
| Charged | 9,069 / 7,710 | 10,337 / 14,546 | 10,088 / 20,743 |
| Buffered | 0 / 10,562 | 0 / 25,582 | 0 / 37,913 |
| Dedicated bands | 0 / 18,776 | 0 / 17,395 | 0 / 14,374 |
| Grid control | 0 / 0 | 0 / 0 | 0 / 0 |

Budget failures were zero throughout. There were 5,883 permutation checks per rule per $n$. Only dedicated bands failed, respectively 4,429, 4,929 and 4,971 times. Positive-measure triple overlaps occurred in 49,369, 59,092 and 62,737 original profiles. The corresponding all-voter overlap counts were 49,369, 41,102 and 33,026. The generators include arbitrary nonempty masks, intervals, interval pairs, disjoint demands, planted common atoms and sparse reports. Lies include strict withdrawals, expansions and simultaneous changes.

**Exact continuum realization of the windows.** In each atom reserve its rightmost tick of length $w=1/768$ as a distinguished window, ordered by atom index before all smaller windows. In the remaining length $31w$, start with one interval. At stage $d=0,1,\ldots$, remove a middle open window from each of the $2^d$ remaining intervals, dividing total removed length $w/2^{d+1}$ equally among them. The gaps fit, the remaining interval diameters tend to zero, and the removed windows are dense there with total length $w$. Thus $P$ has exactly two ticks per atom and total length $r=1/16$. Closing window endpoints does not alter any computation. Every grid-aligned nonempty cell has best-window value exactly $w$. In the buffered scan a partial exclusive prefix stops at an even tick strictly before the rightmost window, so the same maximum is attained in its suffix. A cutoff inside a shared atom needs no inversion of the pool measure because the whole shared atom is selected. All logged payoffs are Python `fractions.Fraction` values computed from integer masks and exact lengths.

Run from this directory with `python3 -B fuzz_t2_retry.py`. This reproduces the trials, planted witnesses, cuttable-grid check and solver-independent impossibility certificate. With `python-sat==1.9.dev26` available, `python3 -B fuzz_t2_retry.py --sat` also reproduces the final five SAT lines of `fuzz_t2_retry_results.txt`. The log uses seed 386375. Trial profile masks are hexadecimal, with the leftmost atom in the low bit. Ordinary outcomes record whole atoms and window atoms. An unsaturated buffered outcome also records the partial prefix atom and its length in ticks. Certificate profiles and outcomes use decimal masks.
