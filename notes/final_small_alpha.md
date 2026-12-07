# Lane 1 — Small-budget frontier

**Open.** Neither the anonymous nor the unrestricted ordered full-domain `(8,3)` search reached a verdict. The lane does not establish a positive normalized ratio below `3/7`, nor rule one out. The exact settlements are **$k_{\max}(2)=3$** and the subclass obstructions below. A new ordered cap-three word rule works on arbitrarily many labels when every ballot has at most five approvals. This does not give an unrestricted cake mechanism.

## 1. Restriction, empty reports, and the cap-two certificate

Write $u_A(Y)=|A\cap Y|$. Suppose a rule on $[k]$ is weakly DSIC and serves each nonempty approval mask, even when the opposing mask is empty. For any nonempty $S\subseteq[k]$, define $f_S(A,B)=f(A,B)\cap S$ on all subsets of $S$. For $A,A',B\subseteq S$,
$$
u_A(f_S(A,B))=u_A(f(A,B))\ge u_A(f(A',B))=u_A(f_S(A',B)).
$$
The second agent's proof is identical with the arguments exchanged. Truthful payoffs are unchanged, including their positivity; intersection cannot raise the cap. The same proof preserves anonymity and any pointwise upper cap on the retained profiles. An *exact* output size in the parent becomes an **at-most** bound, not necessarily an exact size in the child. By relabeling, $(k,m)$ SAT implies $(k',m)$ SAT for $1\le k'\le k$; ordered UNSAT at $(k_0,m)$ excludes all ordered and anonymous rules at $k\ge k_0$. Anonymous UNSAT alone would only exclude anonymous rules. The checker verifies all 127 projections of the supplied seven-label table: 78,124 projected profiles and 9,565,936 utility-preservation/DSIC comparisons.

Two useful reductions:

- **Prune to the report union.** Truthful utility is unchanged and deviation utility can only fall. Conversely, if the rule is found under this support condition it is already legal for the unrestricted problem. If $Y=f(A,B)$ occurs in a pruned DSIC rule, any $X\subseteq Y$ can deviate to $A$ against $B$, so $f(X,B)$ must cover $X$; then the second agent at $(X,X)$ can deviate to $B$, forcing $f(X,X)=X$. Thus the union-pruned global range is precisely the downward-closed set of fixed diagonals. On the supplied $(7,3)$ table there are 64 such sets, including all 35 triples. Maximal menu sizes against singletons are $6,6,6,6,6,5,5$; the largest against any fixed report is 34. Reweighting this table cannot lower the worst-case cost: the three widest labels occur together and have total width at least $3/7$.
- **Empty reports never create a new obstruction to existence.** Extend a feasible nonempty-domain rule by outputting one fixed label of the nonempty report on the empty faces, and nothing at $(\varnothing,\varnothing)$. Against an empty report the nonempty agent already gets one and cannot get more. Against a nonempty report, deviating to empty yields at most one and positivity already gives one. Empty true types are indifferent. Choose the same singleton selector on both faces to preserve anonymity. The checker independently exercises this extension on the seven-label nonempty subtable. Its resulting exact ratio is $1/7$, not the original $1/6$.

**Exact ordered refutation at $(4,2)$, even on masks of sizes 1–3.** The new [positive-hint LRAT certificate](../scripts/final_small_alpha/cap-two-4.lrat.gz) is standalone with the checker, which regenerates all 3,138 input clauses on 1,036 variables. The compressed proof is 3,706 bytes, SHA-256 `699a61d1ab1e2411fd3eca9916f0bc2020569963ef3179d34eaa1e342a9fef23`; decoded it is 10,338 bytes, SHA-256 `0e64f7220264335b9f541a163bc25b78d3d45f2a90b225d1e32bea2daf8a1aad`. Replay checks **265 added clauses** using **1,355 RUP hints**, ending at the empty clause (ID 3403). No agent or label symmetry is assumed. The full [anonymous (3,2) table](../scripts/final_small_alpha/control-3-2.json) passes all 1,024 unilateral inequalities. Together these give $k_{\max}(2)=3$.

## 2. Searches and what their outcomes certify

[Search source](../final_sprint/lane1_small_alpha/search.cpp): C++17 with CaDiCaL 2.1.3, compiled using `clang++ -O3`. Use one Boolean per supported output label. At each profile enforce the cap and a hit for each nonempty report. For each opponent and each set $T$ of $d=2,\ldots,m$ labels, mark $T$ available if any outcome on that line contains it. If $T\subseteq A$, availability implies the truthful outcome at $A$ serves at least $d$ labels. Comparisons at score 1 follow from hitting; at score 0 they are automatic. All satisfying assignments therefore give DSIC. Conversely a DSIC table satisfies the encoding by marking exactly the subsets of its actual menu outcomes and using their actual attainable thresholds. The full-domain runs normalize only the full/full outcome to a prefix by globally renaming labels; they do not impose label equivariance. In anonymous mode both ordered payoff families follow by swapping; independent table replay checks both.

| Search | Domain and symmetry | Observed result |
|---|---|---|
| $(8,3)$ | All 256 masks, anonymous; 337,920 variables and 5,001,271 clauses | **UNKNOWN** at 130,000 conflicts |
| $(8,3)$ | All 256 masks, ordered; 674,816 variables and 10,001,160 clauses | **UNKNOWN** at 85,000 conflicts |
| $(8,3)$ | Sizes 0–4, anonymous, unanchored | **UNKNOWN** at 85,000 conflicts |
| $(8,3)$ | All nonempty masks, anonymous, original seven-label table frozen on its old subdomain after pruning | **UNKNOWN** at 35,000 conflicts |
| $(8,3)$ | All nonempty masks, anonymous, seven-label witness used only for initial phases | **UNKNOWN** at 90,000 conflicts |
| $(7,3)$ | All masks, anonymous | **SAT** control; exact finite ratio $1/7$ for the new table |
| $(6,3)$ | All masks, ordered, order-homogeneous | **SAT**; 4,096 profiles, ratio $1/4$ |
| $(7,3)$ | All masks, ordered, order-homogeneous | **UNKNOWN** at 30,000 conflicts |
| $(8,4)$ | Sizes 1–5, ordered, order-homogeneous | **SAT**; 47,524 profiles, subset-domain ratio $1/5$ |
| $(9,4)$ | Sizes 1–4, ordered, order-homogeneous | **SAT**; restricted domain |
| $(9,3)$ | Sizes 0–3, ordered, order-homogeneous | **SAT**; restricted domain |
| $(10,4)$, $(12,4)$, $(15,4)$ | Sizes 0–3, ordered, order-homogeneous | **SAT**; restricted domains |

Here *order-homogeneous* means that compressing each profile's union to its ordered list gives the same positional output for every occurrence of its word over “1 only”, “2 only”, and “both”. This is a structured search, not a symmetry break for general tables. Finite Ramsey gives a conditional route to an upper bound at fixed $m$: color each $j$-subset by its positional output vector on all $3^j$ union words. For any fixed target size $h$, iterated finite Ramsey for $j=1,\ldots,h$ gives a sufficiently large ambient $k$ such that a $k$-label table must restrict to an order-homogeneous $h$-label table. Only a certified **negative** homogeneous instance transfers by this argument. The positive and unknown instances above give no such obstruction.

[Verification transcript](../final_sprint/lane1_small_alpha/verification.txt) lists byte counts, SHA-256 hashes, domain counts and exact verified ratios for every delivered SAT table. No verdict from a conflict-limited run is used as a theorem. The full runs include all 65,536 ordered profiles, 65,025 with both masks nonempty. With both agents' truthful and deviation masks arbitrary, a positive table would lift to cake budget $3/8$: use fibers $t+j/8$ and integrate cardinality and the pointwise comparisons against the true masks. Generally the finite minimum normalized share is at least $1/k$ on a hitting full table; the continuum lift retains it. An ordered $(8,3)$ refutation would instead give $k_{\max}(3)=7$ by §1. Neither event occurred.

## 3. An infinite family with bounded report size

The [cap-three selector](../scripts/final_small_alpha/word-template-5-3.json) works for every finite *ordered* ground set, for all true reports and deviations of size at most five (including empty). Encode the union of the two reports from left to right, using 1 for agent 1 only, 2 for agent 2 only, and 3 for common labels. Read the output's positional bitmask from the selector. Unlike a list of label-specific solutions, one word selector suffices for all ground-set sizes.

**Why word search and replay suffice.** For either agent, mark a covered subset $T$ of at least two selected labels by its ordered membership pattern relative to the fixed opponent $B$ on $B\cup T$. If a true ballot $A$ contains a subset having the same pattern, an outcome containing that subset can be reached by a deviation in a sufficiently large ordered set. Indeed identify the identical ordered $B\cup T$ in the two profiles and merge the extra ordered labels in each gap, preserving both orders. Conversely, every profitable deviation necessarily gives a mark for some subset of the true ballot that is larger than its truthful score. The verifier independently enumerates the marks from the selector's outcomes and excludes every such pattern above truth. Hitting covers utility threshold 1. This proves DSIC for every finite ground-set size directly; the encoding is also necessary for the class working on all finite ordered sets. Equivalently, each comparison embeds in an order-preserving copy of at most $3r$ labels when reports have size at most $r$.

**Fixed-cap dichotomy for the word encoding.** A cap $m$ works on unboundedly many labels on the **full** domain if and only if the word encoding is satisfiable for every finite report-size bound $r$. For the forward direction use the Ramsey argument of §2 to obtain an order-homogeneous restriction to $3r$ labels and transfer every comparison by the embedding argument. In the reverse direction, take the finitely branching tree of valid word assignments at successive size bounds, with edges given by restriction to shorter ballot sizes. If all levels are nonempty, König's infinity lemma gives a coherent assignment of outputs for all finite words. Restrict this rule to any finite label set. Thus a certified word UNSAT at even one $r$ would prove a finite cap-$m$ label bound, without assuming order homogeneity of the original rules. Satisfiability at the tested bounds does not prove that all levels are nonempty.


This lane found selectors for size bounds 3, 4 and 5 at cap three, and size bounds 3 and 4 at cap four. The cap-three size-six word instance had 322,335 variables and 13,096,951 clauses and returned **UNKNOWN** (130,000 conflict limit, 130,002 reported). The exact worst normalized share for the size-five cap-three selector is $1/5$ (attained once the ground set has at least ten labels). On cake types promised to have at most five approvals per equal-width fiber, its lift works at $3/k$ with deviations subject to the same promise, so that *restricted* problem admits arbitrarily small budgets. In the unrestricted domain, truncating to the first $j$ and last $5-j$ labels does not fix the problem: all 36 choices of the two agents' truncation splits fail DSIC on eight labels. These bounded-report searches do not certify any full-domain result below $3/7$.

## 4. Cap four: exact obstructions for structured approaches

**Local balance fails even on five labels.** For all integers $r\ge2$, a cap-$2r$ DSIC rule on $2r+1$ or more labels cannot always deliver $r$ labels to each agent at disjoint profiles of sizes $r,r+1$ (in either order). On each fixed $(2r+1)$-element set $V$, at least
$$
\left\lceil \frac{r-1}{r}\binom{2r+1}{r}\right\rceil
$$
of the ordered disjoint $r,r+1$ or $r+1,r$ profiles are deficient in this sense; under anonymity, at least half the unrounded bound, rounded up, are deficient among unordered profiles.

**Proof.** In a bipartite graph put the $r$-subsets $P$ on the left and $Q$ on the right. Join disjoint $P,Q$, and mark the edge by the one leftover point $x=V\setminus(P\cup Q)$. The left vertex stands for the ordered profile $(P,V\setminus P)$; the right stands for $(V\setminus Q,Q)$. A nondeficient vertex's outcome is its whole $r$-set and exactly $r$ labels of the complementary $(r+1)$-set, so it drops exactly one edge mark among its $r+1$ neighbors. Suppose neither endpoint is deficient and neither drops $x$. At the true profile $(P\cup\{x\},Q\cup\{x\})$, each agent can secure all $r+1$ approved labels by deviating to its corresponding $r$-subset. DSIC would require serving their union of $2r+1$ labels. Thus each edge must be accounted for by a deficient endpoint or by a dropped mark. For $N=\binom{2r+1}{r}$ there are $N(r+1)$ edges and $2N$ vertices. If $b$ vertices are deficient they can account for at most $2N+rb$ edges together with the other vertices. In anonymous mode the same argument uses the undirected disjointness graph with $N$ vertices and $N(r+1)/2$ edges. This proves the bounds. The checker enumerates all incidences for $r=2,\ldots,6$.

In particular, on every five-label subset at cap four there are at least **5 of 20 ordered**, or **3 of 10 anonymous unordered**, deficient disjoint $(2,3)$ profiles. Every per-profile leximin rule on raw counts, or on normalized shares, chooses a $(2,2)$ payoff there; no tie-break can make that class DSIC. This does not rule out a hitting rule that intentionally gives some agents only one label.

**Symmetric coordinate doubling cannot work.** Suppose a single label involution exchanges at least four disjoint pairs, and the rule is equivariant under it. Restrict reports to unions of those four pairs and project outputs to them. The reports are invariant, hence the outcomes must be invariant and select full pairs. At cap four these outcomes keep at most two pairs; payoffs are twice their pair counts. The quotient would be an ordered $(4,2)$ hitting DSIC rule, contradicting the certificate. This applies to $k=10,11,12,15$, regardless of any labels outside those four pairs. It does not exclude asymmetric lifts.

**Small opponent-dependent menus.** If the opposing report is one singleton, any maximal outcome covers at most $m-1$ other labels, yet hitting requires the maximal menu to cover them all. Hence at least `ceil((k-1)/(m-1))` options are necessary against each singleton. A common menu independent of the opponent cannot work when $m<k$: take any inclusion-maximal member $Y$ of that menu and use $Y$ as agent 1's true type. Every maximizing choice at that type must equal $Y$, regardless of the opposing singleton, so $Y$ would have to include all labels.

For a tested small menu family, partition the labels into consecutive blocks of size at most 3 and offer each block augmented by the opposing report's least label (use the blocks alone if empty). Agent 1 chooses an approval maximizer, first block on ties, and the rule prunes to the report union. This gives cap four, hitting, and automatic first-agent DSIC for all masks, but **fails agent 2 DSIC** at each requested $k=10,11,12,15$: masks $(8,88)$ give output 8; agent 2 reporting 80 instead gives output 24, improving her true count from 1 to 2. The exact program tests the counterexample and replays the menu on the first seven coordinates. Neither restricted word searches nor these obstructions settle unrestricted cap four.

## 5. Continuum counterexamples at both target budgets

The exact `Fraction` fuzzer uses 6,300 seeded quadruples per rule/budget pairing of single- or two-interval reports and deviations, both agents, four rules and two budgets: **100,800 rule/budget/deviation trials** (each pairing draws a separate sample). A positivity violation here is a trial whose truthful profile has some zero utility. No candidate passes.

| Rule | Budget $2/5$: positivity / DSIC violations | Budget $1/3$: positivity / DSIC violations |
|---|---:|---:|
| Union of independent left prefixes, each of quota $\varepsilon/2$ | 0 / 1,125 | 0 / 1,158 |
| Dyadic halves, union of per-agent prefixes of quota $\varepsilon/4$ in each half | 0 / 828 | 0 / 840 |
| Common prefix first, then split the residual quota across exclusive prefixes | 0 / 646 | 0 / 663 |
| Single length-$\varepsilon$ window maximizing total approval, tie left | 1,672 / 306 | 1,992 / 343 |

No tested outcome exceeded budget. Analytically, for the first two rules let $t$ be the relevant prefix quota, $A=[0,2t]$, $B=[0,t]$, and deviate to $[t,2t]$. Truth receives $t$; the deviation receives $2t$. For common-first use $t=\varepsilon/2$ and add $[2t,3t]$ to $B$. Truth receives $3t/2$, but the same deviation receives $2t$. For the window, take $[0,\varepsilon/4]$ and $[1-\varepsilon/4,1]$: the gap exceeds the window length and at least one agent receives zero. These are refutations of the named rules, not of non-fiber-local mechanisms.

## 6. Reproduce

[Promoted verifier](../scripts/verify_small_alpha.py) · [Runtime evidence](../scripts/final_small_alpha/)

From the repository root, run:

```sh
python3 -I -S -B scripts/verify_small_alpha.py
```

No SAT library or third-party Python modules are needed. The verifier reads the [existing seven-label witness](../scripts/witness-7-3-anonymous.json) in place. For fresh search, see [reproduction commands](../final_sprint/lane1_small_alpha/search_runs.sh) and the corresponding `.log` files. Raw failed/unfinished traces are not certificates and are not used in replay.
