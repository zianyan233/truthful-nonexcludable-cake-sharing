# 016 — Pareto-optimal cake sharing below 2/3

**Result: a restricted impossibility, not a resolution of Open Problem #2.**
On each of the equal 4-, 5-, and 6-fiber grids, **no finite number of nested parameter-prefix tiers** satisfying both weighted stage inequalities can even give every agent positive utility at the specified budget. This includes the proposed four-tier scans, and allows asymmetric tables and different tiers to serve as the first universal hitting tier for each agent. The same obstruction holds on all three requested unequal-width grids and one additional six-label grid. The seven-fiber search at 4/7 has no certified verdict. A separate non-grid argument rules out report-independent exclusive priority schedules, even with different priorities for the two agents.

The model is the one in [the project paper](../paper/main.tex): nonempty finite unions of nondegenerate closed intervals, shared access to all selected cake, true utility given by intersection length, and a weak budget `|Y| ≤ α`. Endpoints are ignored in utility comparisons. We do not assume anonymity or position obliviousness. The latter distinction matters: [Bei, Lu and Suksompong, Theorem 6.2](https://arxiv.org/html/2112.05632#S6.Thmtheorem2) assumes position obliviousness in addition to PO and truthfulness.

## 1. The one-sided horizon obstruction

Give the labels positive widths $w_1,\dots,w_k$ with total $W$. Identify each label with a consecutive block of length $w_j/W$ and use the same affine parameter $t\in[0,1]$ within each block. Write $w(S)=\sum_{j\in S}w_j$. A parameter slab of width $h$ visiting a mask $S$ uses cake length $h\,w(S)/W$. Reports and deviations in the cake problem are nonempty; their **local** masks may be empty. All slab counterprofiles below have legal nonempty global reports after closing positive-length pieces.

For ordered masks $(A,B)$, fix nested tables
\[
C=A\cap B=P_0\subseteq P_1\subseteq \cdots \subseteq P_r=U=A\cup B .
\]
Scan $C$ first, then $P_j\setminus P_{j-1}$ in increasing $t$ for each successive $j$. Stop at the budget or the end of the union. At each internal $P_j$, for each role and fixed opponent, require
\[
\begin{aligned}
w(P_j(A,B)\cap A)&\ge w(P_j(R,B)\cap A), &&\text{(I1)}\\
w(P_j(A,B)\setminus A)&\le w(P_j(R,B)\setminus A),&&\text{(I2)}
\end{aligned}
\]
where the display writes the first role's inequalities; impose both for the second as well. These are hypotheses on the class being ruled out, not an assertion that weak DSIC alone implies them at every stage of every multi-tier scan.

**Lemma.** If a scan of this type always serves both agents positively, some internal table hits both nonempty ballots at every cell and satisfies a single-agent cap in **at least one** of the two orientations. In that orientation it selects weight at most $W\alpha$ whenever the specified role is absent. Neither role need have reached its first hitting table at the same tier.

**Proof.** For each role $i$, let $b_j^i$ be the largest normalized weight $w(P_j)/W$ over cells where $i$ is absent. It is nondecreasing in $j$, starts at 0, and ends at 1. Let $h_i$ be the last index with $b_{h_i}^i\le \alpha$. Suppose $P_{h_i}$ misses a nonempty ballot of role $i$ in some cell. Place that cell on a short late slab. Let $i$ have no other approvals. On an earlier slab use an absent-$i$ cell attaining $b_{h_i+1}^i>\alpha$, with width $s\in(\alpha/b_{h_i+1}^i,1)$; the late slab fits in the remaining length. The earlier slab alone offers more than the budget by the time the scan could reach the late slab in tier $h_i+1$. No earlier tier visits an approved point of $i$. Thus $i$ gets zero, a contradiction. In particular $h_i$ is internal, since common cake alone misses disjoint nonempty ballots. At tier $h=\max(h_1,h_2)$ nesting preserves both hits and the role whose horizon equals $h$ still has its cap. Swap role names if needed to put the cap at $(A,\varnothing)$. The argument uses only nesting and the prescribed scan order; the inequalities matter when the resulting table is refuted. ∎

**Why the requested four-tier ladder does not help.** Under the stated Lead 1 requirements, $P_1$ itself is a valid candidate for the three-tier class; dropping $P_2$ preserves PO, weak DSIC and positivity (proof below). Conversely, if $P_1$ exists then $P_2=U$ is permitted by the weak inclusions and satisfies both inequalities. The extra tier can change outcomes but does not enlarge existence under these requirements. The horizon lemma goes further by dropping the assumption that $P_1$ hits both agents, and even the assumption that the two roles have a common hitting tier that is capped in both orientations.

**Why a weighted three-tier witness would suffice.** A common-first scan takes $\min(\alpha,|C|)$ common length and $\min(\alpha,|U|)$ approved length, maximizing the sum of the two utilities and hence giving PO. For incentive compatibility, compare truth and a lie at the same position in the tier-parameter order. On each fiber, (I1) and (I2) compare truthful utility and false mass in the right directions. At $\varnothing,C,U$ they hold without assumptions on internal stages. Integrating over $t$ proves the comparisons at that position. If the lie stops earlier, use (I1) and monotonicity; if it stops later, use (I2), monotonicity of false mass and truthful spending of $\alpha$. If the truthful union fits, the truthful outcome already gives the agent all of her approvals. This argument works with any finite number of stages satisfying the two inequalities.

For a three-tier scan, suppose $P$ hits both and obeys both single-agent caps $b\le \alpha$. Let $\delta=\min_j w_j/W$. A cutoff in common gives each agent $\alpha$; a cutoff at or after the end of the intermediate tier gives each at least a $\delta$ share. If the cutoff is within the intermediate tier at parameter $s$, the truthful false mass is at most $bs$ by (I2) against the local empty deviation, since beyond $s$ only common cake was taken. Thus for truthful utility $v$, $\alpha-v\le \alpha s$, or $1-s\le v/\alpha$. The measure of present fibers up to $s$ is at most $v/\delta$ by hitting; beyond $s$ it is at most $1-s$. An agent's demand length is at most the measure of its present fibers. Hence the normalized share is at least $\alpha \delta/(\alpha+\delta)>0$. Local inequality comparisons with empty masks are legitimate here, even though an entire globally empty report is outside the model.

## 2. Frozen refutations (Leads 1 and 3)

All rows are **ordered one-sided** UNSAT: hit both, obey both inequalities for both roles, but impose the weight cap only at $(A,\varnothing)$. No cap is placed at $(\varnothing,B)$ unless also $B=\varnothing$, nor at any two-present cell. Thus each refutation excludes the one table required by the horizon lemma. Widths are integral, so a refutation at cap $c$ excludes all positive budgets strictly below $(c+1)/W$ within the class, including the listed test budget.

| Widths | Cap | Tested $\alpha$ | Excludes budgets below | CNF variables | CNF clauses | Hinted RUP additions |
|---|---:|---:|---:|---:|---:|---:|
| `1,1,1,1` | 2 | 1/2 | 3/4 | 2,847 | 8,595 | 32 |
| `1,1,1,1,1` | 3 | 3/5 | 4/5 | 17,624 | 70,670 | 1,906 |
| `1,1,1,1,1,1` | 3 | 1/2 | 2/3 | 105,502 | 553,877 | 1,811 |
| `2,2,1,1` | 3 | 1/2 | 2/3 | 3,167 | 9,394 | 1 |
| `2,2,2,1,1` | 5 | 5/8 | 3/4 | 19,748 | 77,659 | 2 |
| `3,2,2,1,1` | 5 | 5/9 | 2/3 | 20,530 | 79,533 | 1 |
| `2,2,2,2,1,1` | 6 | 3/5 | 7/10 | 117,331 | 608,758 | 37 |

**Encoding.** Each cell gets exactly one outcome from the enumerated masks containing the common set, contained in the union, hitting both ballots when nonempty, and respecting the cap where imposed. For each fixed opponent and each role, a chosen outcome activates its menu entry. For each true mask the menu entry implies the highest threshold it attains for each of the two scores $w(P\cap A)$ and $-w(P\setminus A)$; threshold implications propagate downward. A truthful choice excludes the first threshold above its attained score. Hence a profitable deviation for either score would cause a contradiction. Conversely, a valid table extends to the auxiliary variables by marking just the selected menu outcomes and the thresholds they attain. The clauses do not assume an ordering of labels or preferences between roles.

Glucose 4 generated the refutations. `drat-trim -U -p -L` reduced the solver traces to positive-hint LRAT. The archived proofs omit deletion lines; retaining proved clauses is sound. The independent stdlib replay regenerates the CNFs, checks the gzip-file SHA-256s, follows unit hints under the negation of each added clause and requires a final empty clause. The three-tier equal-grid proofs in [Ultra Lane 1](../notes/ultra_po_below_23.md) use a cap in both orientations. The one-sided projection is what allows these new refutations to cover arbitrary finite ladders in the stated class.

## 3. The seven-fiber case (Lead 2)

At equal widths and cap 4, we used CaDiCaL 1.9.5 on ordered cells. The strict model requires $P=C\cup(U\cap K)$ for a hitting mask $K$ of weight at most 4. The relaxed model directly chooses $P$ and caps only cells with an empty ballot. The strict model keeps all exclusive bits of $P$ in $K$; no common bit is needed if those bits already hit both ballots, otherwise a cheapest common bit suffices where there is common cake. The symmetry break jointly sorts the two membership bits at $(U,\varnothing)$ and $(\varnothing,U)$ in each equal-width class. A simultaneous renaming gives this order for any solution, so this is not a label-equivariance assumption. We also tried valid six-label cuts: if an empty-opponent six-label ballot kept at most 3, (I1) with it as truth would bound every sub-ballot by 3. Restriction to that six-label subuniverse would then contradict the certified one-sided result. The full ballot is forced to keep at least 4 by the same (I1) comparison to a six-label report.

See [search log](../omega_sprint/lane2_po_below_23/seven_fiber_search.txt) for configurations and observed statuses. An unfinished or bounded run is not a refutation.

## 4. Non-grid priority and window obstructions (Lead 4)

**Report-independent exclusive priority, even with different orders for the two roles.** Suppose that after common cake the sole approvals of role $i$ visited by scan position $t$ are its exclusive report intersected with a predetermined nested measurable family $E_i(t)$. Assume the two families increase from empty to full and their measures are continuous, including the tie-breaking used by the rule. This covers a single anchored left/right window, fixed sequences of dyadic-window passes with a fixed tie-break within passes, and a fixed priority between agents whose individual orders are report-independent. It need not be a fiber-grid rule. If such a schedule returns admissible outcomes, its normalized ratio is zero for **every** $0<\alpha<1$, without using DSIC.

To prove this, choose $s\in(\alpha,1)$ and take a time when $|E_1(t)|=s$. If $E_2(t)$ is not full in measure, use that time; otherwise use an earlier time when $|E_2|=s$, at which $|E_1|\le s<1$, and swap roles. Thus one role's early region has measure $s$ and the other still has a positive-measure complement. For arbitrary $\eta>0$, choose an interval $J$ of length less than $s-\alpha$ and with at most an $\eta$ fraction inside the second role's early region, using a density point of its complement. Give the second role $J$ and the first the closed complement of $J$ up to endpoints. They are disjoint in measure. The first role alone offers at least $s-|J|>\alpha$ by the chosen time, so the second gets at most an $\eta$ share. This proves the zero infimum using only legal reports.

**A restricted adaptive variant.** Even if the rule chooses the left or right exclusive prefix based on the full report pair, it fails at every $\alpha<1/2$. Give one role both ends of the cake, each of length $d$ with $\alpha<d<1/2$, and give the other role the middle. Either selected prefix spends the entire budget before reaching the middle. The verifier checks frozen rational examples at $3/7$ (either orientation) and $3/5$ (left-anchored orientation).

**Why a predetermined finite list of profiles cannot prove a general impossibility.**
For any finite family of legal reports and any $0<\alpha<1$, partition the cake at all their endpoints. Fix a set $S$ taking the left $\alpha$ fraction of each positive-length partition atom. For all reports, run the three-tier spatial scan common first, then $(U\setminus C)\cap S$, then the rest of the union; within tiers use left-to-right order. PO and weak DSIC hold on the **entire** interval-set domain: at each point and each stage the indicator rule is respectively common, union on $S$ and common off $S$, or union, so (I1)/(I2) hold pointwise and the same cutoff argument applies.

For reports from the fixed finite family, the scan gives each role at least an $\alpha$ share. Indeed $H=U\cap S$ has measure at most $\alpha$, and $|H\cap A|=\alpha|A|$ for any reported ballot $A$. If common fills the budget, each role gets $\alpha$. Otherwise all common cake is taken; adding $C\setminus H$ to $H$ can displace at most its own length from $H$, and each role values all that added common cake. This proves the bound. There is no contradiction with the preceding priority obstruction: $S$ is chosen for the particular finite family, and the unrestricted ratio of this fixed-$S$ mechanism is zero. In particular a universal impossibility based on a predetermined finite list of concrete interval reports and deviations cannot succeed solely from PO, weak DSIC and positive normalized utility on that list. An adaptive argument using outcomes to define new reports, or a proof exploiting richer domain structure, would not face this limitation.

These arguments do **not** exclude an arbitrarily translated interior window clipped to the exclusive union, adaptive dyadic selection not representable by fixed nested orders, or arbitrary PO mechanisms. Nor do the grid certificates exclude stage inequalities failing individually but compensated by the report-dependent cutoff. The existing [3/7 non-PO construction](../notes/ultra_below_half.md) does not answer this question.

## 5. Reproduce

From the repository root, run:

```sh
python3 -I -S -B scripts/verify_po_below_23.py
```

The default path needs Python 3.10+ and only the standard library. It also checks the frozen window counterprofiles and exhaustively tests the fixed-partition control at budgets 1/3 and 4/7. The [verifier](../scripts/verify_po_below_23.py) loads the [manifest](../scripts/omega_po_certs/certificates.json), seven LRAT proofs, and [window counterprofiles](../scripts/omega_po_certs/window_counterprofiles.json) from `scripts/omega_po_certs/`. `--help` lists optional SAT search flags; search (not verification) requires PySAT. All temporary solver and trimming files were local to this lane.
