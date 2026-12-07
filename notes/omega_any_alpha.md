# Omega Sprint 015 — Can two agents be served at every budget?

**Open.** The best full-domain construction verified here remains the seven-label, cap-three rule: at every budget $\alpha\ge 3/7$ it has exact normalized ratio $1/6$. At $3/8$, CaDiCaL195 found an [anonymous cap-three table](../scripts/omega_any_alpha/witness-8-3-sizes-1-2-3.json) for all reports of sizes **1, 2, or 3**, but returned no verdict when all eight-label reports (including empty reports) were allowed. The restricted table is an exact finite result, not a cake-sharing mechanism for unrestricted reports.

This sprint also establishes two scoped obstructions: a support-only block gate cannot drop any approved continuum block while preserving both DSIC and strict positivity, and a seven-label rule whose three-label outputs are Fano lines is impossible even without anonymity. Neither rules out arbitrarily small budgets for general mechanisms.

## 1. Reverse-engineering the seven-label witness

Use integer masks, with label $j$ at bit $2^j$. The [supplied table](../scripts/witness-7-3-anonymous.json) is the existing byte-identical repository witness. Its entry at $(a,b)$ is `table[128*a+b]`. The verifier checks all ordered profiles and evaluates each unilateral deviation against the **true** mask. It includes mask zero, since legal nonempty continuum reports can be empty on individual fibers.

It is without loss to **prune each output to the union of the two reports**. This preserves each truthful utility, while a unilateral deviation can only lose true utility from having unreported labels removed. This observation also holds in the continuum, up to endpoints. We use the pruned table for structural conclusions; the original and pruned tables both pass the full check.

| Inspection of the pruned witness | Result |
|---|---|
| Equal singleton reports | Exactly that singleton, all 7 cases |
| Distinct singleton reports | Exactly their pair, all 42 ordered cases |
| Two disjoint pairs | Exactly one label per agent, all 210 ordered cases |
| Full vs. singleton $1,2,4,8,16,32,64$ | Outputs $3,3,5,9,84,42,82$, respectively |
| Full vs. empty; full vs. full | Outputs $82$ and $7$, respectively |
| Sizes of maximal menus vs. the seven singletons | $6,6,6,6,6,5,5$ |
| Sizes of maximal menus vs. empty and full | $15,34$ |

For fixed opponent $b$, the menu consists of outcomes $F(x,b)$ over all reports $x$; only its inclusion-maximal masks matter for maximizing approval cardinality. DSIC says $F(a,b)$ maximizes $|S\cap a|$ over that menu, with the corresponding condition for the other agent's menu. Conversely, those two maximization conditions imply DSIC directly. The first four singleton menus consist precisely of all pairs containing that singleton; the last three also have attainable triples. For example, $b=1$ has maximal menu $\{3,5,9,17,33,65\}$, whereas $b=64$ has $\{65,68,72,82,96\}$. The full-opponent menu contains 34 of the 35 triples, missing mask $104$. All 35 triples still occur somewhere in the **pruned** table. Giving labels unequal widths cannot lower its worst-case budget below $3/7$: the three largest widths sum to at least $3/7$, and that triple occurs. This cost argument does not assume that unequal widths preserve DSIC.

### Cake lift, with its exact ratio

For a full-domain hitting DSIC table of cap $m$ on $k$ equal labels, use fibers $t+j/k$, $0\le t<1/k$, $0\le j<k$. Read the two true or reported masks at each $t$, apply the table, and retain the translated selected labels. A finite union of reported intervals gives a finite partition at translated endpoints; take closures of the selected positive-length pieces and merge touching intervals. Endpoints do not affect any comparisons or the budget.

The selected length is $\int_0^{1/k}|F(a(t),b(t))|\,dt\le m/k$. For a deviation evaluate both outcomes on the same true mask and integrate the pointwise DSIC inequalities. A nonempty mask's verified share $r$ integrates to $u_i\ge r|W_i|$. At the constant seven-label profile $(1,126)$, the table chooses $65$, and agent 2 receives one of six approved labels. Both reports are legal cake types, and pruning leaves this output unchanged. Thus $1/6$ is attained, not just guaranteed. This proof needs the full finite report domain; a legal continuum deviation may induce arbitrary masks.

## 2. Why the tested recursions fail

### 2.1. General obstruction for OR-of-block gates

Partition the cake into finitely many positive-length intervals $J_j$. A support-only gate selects a set of allowed blocks solely from the two sets of indices on which the reports have positive measure. The public outcome must be contained, up to null sets, in the allowed blocks. **Even if the allocation inside those blocks reads the complete reports, DSIC and strict positivity imply that the gate must allow every block appearing in either report's support.**

Proof: suppose support pair $(S,T)$ omits $j\in S$. Fix a finite positive-length report inside $J_j$ and a second-agent report with support $T$. Reporting only the $J_j$ portion gives the first agent positive utility $\delta$ on that report by strict positivity. Now take a true type consisting of the same $J_j$ portion plus positive-length pieces of total length less than $\delta$ in the other blocks of $S$. The true support is $S$, so truthful utility is less than $\delta$. Deviating to the fixed single-block report gives at least $\delta$ of true utility. If $S=\{j\}$, omission already violates positivity. Swap agents for the other support. This uses no uniform positive guarantee and no locality assumption on the inner rule. It rules out a gate that sometimes caps the number of allowed blocks below the number of approved blocks; it does not rule out using real-valued or full-mask information to choose where to spend the budget.

The specific OR tensor products fail even on **finite equal labels**, where the small-piece argument does not apply. For an outer cap of $m$ on $k\ge m+2$ blocks, pin the opponent to one block and suppose the first agent is present in all other blocks. Some block $x$ of that agent must be dropped. Give the agent a full inner ballot in $x$ and singleton inner ballots elsewhere. At truth she can get at most $m-1$ labels, since the opponent's block must be allowed. Reporting only the full ballot in $x$ preserves it and forces $x$ to be allowed. If the inner full-vs.-empty outcome has size at least $m$, this deviation wins. For the Condorcet rule $(k,m)=(3,2)$, even though $k=m+1$, the explicit outer profile in the verifier drops a block and gives a gain of $1\to2$. For the seven-label rule the test gives an actual gain of $1\to3$ on 49 labels, with outer masks $65\to3$. These same deviations persist at deeper levels of the respective self-product: use just one fixed descendant label in each active terminal block of the two-level example. Local hitting preserves that label whenever selected, and no approved descendants lie elsewhere. Taking mask profiles constant on a fiber gives genuine cake deviations at budgets $4/9$ and $9/49$, respectively. These products are budget-feasible and hitting, but are not truthful.

### 2.2. Projective-line and binary-tree tests

**Fano lines do not work as the only allowed triples.** Label the seven points by nonzero three-bit vectors and let a line be $\{x,y,x\oplus y\}$. The four points with high bit 1 meet each line in at most two points. Restrict both reports and deviations to those four labels and project all outcomes to them. Utilities and positivity survive projection, but every output now has size at most two, impossible by the ordered four-label certificate below. The same argument rules out using only triples that are projective lines on the nonzero vectors of any dimension at least three, by restricting to an affine two-plane not containing zero.

**Two root-to-leaf chains do not suffice** on a tree with at least four leaves: their union hits at most two leaves. Restricting reports to four leaves gives the same cap-two obstruction. This does not address arbitrary tree-based menus whose outputs can occupy more than two leaves.

**One direct full-mask candidate also fails.** For labels represented by $1,\ldots,k$ as binary vectors, allow every linearly independent outcome of at most $m$ labels. Among outcomes contained in the report union, maximize the minimum approval count, then the sum of approval counts, then choose the smallest integer mask. This does not collapse reports to ORs. It hits all nonempty ballots for $m\ge2$, since any two distinct nonzero vectors are independent. But for $(k,m)\in\{(3,2),(7,3),(9,4),(10,4),(15,4)\}$, the true masks $(5,3)$ get output $3$; a deviation from $5$ to $4$ gives output $5$, raising true utility from one to two. Only the first three labels are in the report union, and their vectors sum to zero, so the counterexample survives the larger caps. This refutes that selection rule, **not** the existence of a truthful selector among independent outcomes.

### 2.3. Exact four-label certificate and scope

The [included 56-deletion certificate](../scripts/omega_any_alpha/cap-two-ordered-deletions.txt) is from the paper's finite cap-two proof. The verifier replays it without SAT. On four labels use ordered reports with masks $1,\ldots,14$. Initially each cell has all size-one or size-two hitting outcomes. At $(3,12)$, a relabeling within the two disjoint pairs may set the output to $5$ without assuming label equivariance. For adjacent profiles $p,q$ that differ only in one agent's report, delete a candidate $s$ from $p$ if **every** remaining candidate $t$ at $q$ violates one of the two directed DSIC inequalities. Each deletion is therefore necessary; the final domain at $(6,10)$ is empty. No anonymity, empty report, or full report is needed. The projection argument applies to any larger label set with such a four-label restriction. These are exact obstructions to the stated subclasses, not lower bounds on the budget of all cake-sharing rules.

## 3. SAT and the remaining frontier

The optional `search_fibers.py` uses a Boolean per supported output label and enforces hitting and the cap. For each opponent, an outcome containing a set of $d\ge2$ labels marks that set available. Availability of a set inside the true ballot forces the truthful choice to contain at least $d$ true labels. The $d=1$ comparisons follow from hitting, and $d=0$ is automatic. These constraints are necessary and sufficient: a genuine table assigns the indicators from its actual outcomes, and a strict incentive violation would activate a forbidden threshold. Pruning to the report union does not restrict existence for the unrestricted search. The symmetry break renames labels so the full/full outcome is a prefix, then uses the residual permutation within the complement to normalize its diagonal cell. This does not impose equivariance. The Fano variants do not use these symmetry constraints. In fact, imposing transitive label equivariance would be unsound here: both full ballots are invariant, so the outcome at full/full would be invariant as well, forcing it to be empty or full. Hitting and a cap below $k$ rule out both.

The [saved solver log](../omega_sprint/lane1_any_alpha_n2/solver-runs.txt) distinguishes **SAT**, **UNSAT**, **UNKNOWN** and any stopped run. The independent verifier checks the positive witnesses and the cap-two/Fano obstruction, not the time-bounded solver's search decisions.

| Equal labels and cap | Reports and search scope | Result |
|---|---|---|
| $(1,1)$ | All masks, always keep the label | Exact ratio 1; boundary budget 1 |
| $(3,2)$ | All masks, Condorcet control | Exact ratio $1/2$ |
| $(7,3)$ | All masks, frozen witness | Exact ratio $1/6$ |
| $(8,3)$ | Sizes 1–3 only, anonymous | **SAT**; 8,464 ordered profiles, 1,557,376 DSIC comparisons, exact ratio $1/3$ on that domain |
| $(8,3)$ | Sizes 1–4 only, anonymous | **UNKNOWN** after 25,000 conflicts |
| $(8,3)$ | All masks, anonymous, two symmetry anchors | **UNKNOWN** after 90,000 conflicts |
| $(8,3)$ | All masks, supplemental searches: frozen pruned seven-label subtable (unanchored), and a separate one-anchor run (not frozen) | Both stopped without a verdict |
| $(7,3)$ | All masks, independent triples, anonymous | **UNKNOWN** after 25,000 conflicts |
| $(7,3)$ | All masks, triples restricted to Fano lines | **UNSAT**, independently proved above even for ordered rules |
| $(9,4)$ | Sizes 1–3 only, anonymous | **SAT**; 16,641 ordered profiles, 4,293,378 DSIC comparisons, exact ratio $1/3$ on that domain |
| $(9,4)$ | Sizes 1–5 only, anonymous | Stopped without a verdict |
| $(9,4)$, $(10,4)$, $(15,4)$ | Full-mask binary independent leximin construction | Explicit strict deviation in each; no general verdict |

For comparison, restricted domains can admit arbitrarily small cap/label ratios without addressing the question. For any $r\ge2$, on masks of size at most $r$ over any number of labels, output the union except when both reports have size $r$ and are disjoint; in that case output a fixed $r-1$ choices from each. Cap is at most $2r-1$. The only players not fully served at truth in this rule have a size-$r$ mask disjoint from their opponent. Any different admissible report omits at least one of those $r$ labels, which cannot be present in the opponent's report or in the output. Thus deviation cannot improve on $r-1$. In particular cap three never needs a bound on $k$ for ballots of size at most two. The new restricted $(8,3)$ result rules out a cap-three refutation using only nonempty sizes 1–3 at eight labels. It does not determine the exact cap-three limit.

An infinite sequence of full-domain hitting/DSIC tables with $m/k\to0$ would suffice for all $\alpha>0$ by the lift in §1. No such sequence, full-domain witness below $3/7$, or general positive lower bound on feasible budgets is established here. For finite search, the most direct next target is to settle the **full** $(8,3)$ instance or find a certifiable refutation on a domain that allows larger masks or empties; a refutation of anonymity alone would still leave ordered rules open.

## 4. Reproduce

Run from the repository root with Python 3.10 or later. The [verifier](../scripts/verify_any_alpha.py) reads the seven-label witness from scripts/ and the remaining data from scripts/omega_any_alpha/. Its [verified output](../omega_sprint/lane1_any_alpha_n2/verification.txt) is also saved:

```sh
env -u PYTHONPATH python3 -I -S -B scripts/verify_any_alpha.py
```

Optional fresh search: the commands below are from the original lane and assume a separate scratch copy of that lane (do not run them in the repository root or the archived sprint directory).

```sh
mkdir -p .deps/tmp
TMPDIR="$PWD/.deps/tmp" python3 -B -m pip install --no-cache-dir --target .deps 'python-sat==1.9.dev26'
PYTHONPATH="$PWD/.deps" python3 -u -B search_fibers.py 8 3 --conflicts 90000
PYTHONPATH="$PWD/.deps" python3 -u -B search_fibers.py 8 3 --sizes 1,2,3 --conflicts 45000 --witness .deps/rebuilt.json
rm -rf .deps
```
