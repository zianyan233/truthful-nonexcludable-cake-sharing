# 011 — Pareto optimality below $2/3$: obstruction for equal-fiber prefix scans

**Verdict.** The two-sided hitting-rule search is **UNSAT** at $(k,m)=(5,3)$ and $(6,3)$, even with ordered agent roles and no anonymity constraint. In fact, on the equal five- and six-fiber grids, **no** deterministic common / intermediate / residual parameter-prefix scan with an arbitrary local intermediate set is PO, weakly DSIC, and positive at $\alpha=3/5$ and $\alpha=1/2$, respectively. This stronger result does **not** decide whether a different deterministic continuum mechanism achieves a positive ratio at either budget.

## 1. Frozen-table audit and SAT results

Masks code subsets of labels $0,\ldots,k-1$ in little-endian bit order. A table is indexed by $2^k a+b$. All local ballots and deviations, including the empty mask, are admitted. In the following audit, each entry gives the number of violations of (I1), (I2) for the indicated agent. Each inequality has $2(2^k)^3$ checks across both agents.

| Frozen rule | Agent 1 (I1, I2) | Agent 2 (I1, I2) |
|:---|---:|---:|
| $(5,3)$, anonymous | (62, 633) | (62, 633) |
| $(5,3)$, unrestricted | (34, 490) | (26, 677) |
| $(6,3)$, anonymous | (226, 3552) | (226, 3552) |
| $(6,3)$, unrestricted | (543, 3589) | (699, 3850) |

These are violations for $P$, not for the original $K$. For example, in the anonymous $(5,3)$ table, against opponent mask 7 an agent with true local mask 0 reports 1: $P$ changes from mask 7 to 3, reducing unvalued mass from 3 labels to 2. This also gives a genuine continuum lie, not just a failed sufficient condition. At $\alpha=3/5$, use the four consecutive parameter slabs below. Only the first report changes.

| Width | True masks | Deviating masks |
|---:|:---:|:---:|
| $1/400$ | $(0,7)$ | $(1,7)$ |
| $7/400$ | $(1,0)$ | $(1,0)$ |
| $117/1000$ | $(31,31)$ | $(31,31)$ |
| $63/1000$ | $(0,0)$ | $(0,0)$ |

Each entry means taking the indicated labels on a parameter interval of that width; endpoints may be closed without changing lengths. Both true approvals and both reports are nonempty globally. The truthful utility is $237/400$; the lie gives $119/200$. The verifier checks 16 such exact slab traces, one for each first violation by table, agent, and inequality.

| Case | Strict $K$, anonymous | Strict $K$, unrestricted | All intermediate sets with single-agent cap, anonymous / unrestricted |
|:---|:---:|:---:|:---:|
| $(5,3)$ | UNSAT | UNSAT | UNSAT / UNSAT |
| $(6,3)$ | UNSAT | UNSAT | UNSAT / UNSAT |
| $(4,3)$ | SAT, $r=1/4$ | SAT, $r=1/4$ | — |
| $(5,4)$ | SAT, $r=1/5$ | SAT, $r=1/5$ | — |
| $(7,4)$ | UNKNOWN | UNKNOWN | — |

The $(7,4)$ runs each reached the 50,000-conflict limit; neither is a negative result. A separate intermediate relaxation that caps only $|P\setminus C|$ at every profile was UNSAT in both modes for the two primary cases. This follows independently from the stronger single-agent-cap certificates below. The fractions in the SAT rows are the exact minimum hitting ratios of the frozen tables, not maxima over all tables or claims of sharp continuum ratios.

## 2. Prefix lift for a strict $K$ witness

Let $L=1/k$; label $j$ at parameter $t\in[0,L)$ is the point $t+j/k$. For reported masks $R,B$ on a fiber, write $C=R\cap B$, $U=R\cup B$, and $P=C\cup (U\cap K(R,B))$. Scan $C$, then $P\setminus C$, then $U\setminus P$, resetting the parameter to 0 for each tier. At cutoff take the full prefix of the current tier and all earlier tiers. Stop at the first cutoff of total length $\alpha$, or take the whole union if it fits. All reports have finitely many endpoints, so mask pairs are constant off finitely many parameter breakpoints; cumulative length is continuous and piecewise linear. The resulting cake is a finite interval union, with a canonical choice obtained by closing its positive-length components. Endpoints do not affect any argument.

**PO.** At any profile, write $c=|C|$, $u=|U|$ for the continuum lengths. The scan takes $\min(\alpha,c)$ common length and $\min(\alpha,u)$ approved length. Any feasible $Y$ has sum of utilities $|Y\cap U|+|Y\cap C|\le \min(\alpha,u)+\min(\alpha,c)$. The scan maximizes that sum, ruling out Pareto dominance.

**Weak DSIC.** Fix true approval $A$ and the opponent. Compare truth and deviation at the same position in the tier-parameter order. On each fiber the comparison uses the same stage $\varnothing,C,P,U$ for truth and deviation. Both inequalities are automatic for $\varnothing,C,U$: truthful $C$ contains all available true common labels and no false labels; truthful $U$ contains every true label and only the unavoidable false labels in the opponent's report. For $P$ use the checked inequalities. Integrating gives no less true utility and no more false selected mass at the common position. If the deviating cutoff is earlier, the first inequality plus monotonicity proves DSIC. If it is later and the truthful union fits, truth gives all of $A$. Otherwise truth spends $\alpha$; its false mass at its own cutoff is no larger than its false mass at the later cutoff, which is no larger than the deviation's false mass there. Subtract from the respective budgets, with the deviation spending at most $\alpha$. This proves weak DSIC for arbitrary interval-set deviations, at every budget.

**Normalized lower bound for $\alpha\ge m/k$.** Let $H$ be the approved portion of the fiberwise $K$ outcome, and $z=|C\setminus H|$. Then $|H|\le m/k$ and $|H\cap W_i|\ge r|W_i|$, where $r$ is the minimum local hitting ratio. If common cake fills the budget, the normalized utilities are at least $\alpha\ge m/k\ge r$; the last inequality follows by testing a full local ballot. Otherwise every common point is selected. By the end of the second tier the scan has offered $H\cup C$; if truncated, at most $\max(0,|H|+z-\alpha)\le z$ of $H$ can be lost. Each agent gains all $z$ new common length, offsetting that loss. Hence the normalized guarantee is at least $r$, giving the certified rational lower bounds in the SAT controls.

## 3. A stronger obstruction: arbitrary intermediate sets

Consider the **same three global scans in parameter order** on an equal $k$-fiber grid, but allow an arbitrary ordered local table $P(a,b)$ with $C\subseteq P\subseteq U$. There need not be a hitting rule $K$ or any cardinality bound when both ballots are nonempty. For this class and a fixed $0<\alpha<1$, positive normalized ratio and weak DSIC require all of the following:

1. **Hitting:** $P(a,b)$ intersects each nonempty ballot. If it misses an agent at one profile, give that agent only that ballot on a tiny late slab. Put the full opponent and the absent agent on the earlier slab of parameter width greater than $\alpha/k$. No common or retained selection on the late slab helps the missed agent. Before the residual scan could reach that slab, it would have encountered the whole earlier approved region, already exceeding budget. The missed agent gets zero.
2. **Single-agent cap:** whenever one ballot is empty, $|P(a,b)|\le\lfloor k\alpha\rfloor$. Otherwise take a slab of that single-agent profile early, with width strictly between $\alpha/|P(a,b)|$ and $L$. The absent agent reports a singleton on a late slab where the other agent is empty. The common tier is empty and the early retained tier spends the budget before reaching the singleton. Both agents are globally nonempty, but the late agent has zero utility.
3. **(I1) for $P$:** suppose a truth/lie pair violates it on one fiber. Place the pair on a small late test slab. Earlier place the agent absent and the opponent full, with width $s\in(\alpha/k,L)$. If that earlier profile has $p$ retained labels, the single-agent cap gives $ps<\alpha$. Choose the test slab short enough that both scans finish visiting all of $P$. The earlier approved mass is $ks>\alpha$, so both finish before residual reaches the test slab. The agent's only true approval is on that slab (a violation of I1 implies the true mask is nonempty). Thus the scan realizes the local I1 violation as a strict gain.
4. **(I2) for $P$:** suppose a truth/lie pair reduces false selected count at $P$. Use a test slab of width $\epsilon$, followed by a slab of width $(k+2)\epsilon$ with the agent a truthful singleton and the opponent empty. By hitting, the singleton is retained. Add an unchanged full-common slab of width $(\alpha-(k+1)\epsilon)/k$. For small enough $\epsilon>0$, these slabs fit in $L$; use empty ballots elsewhere. The full-common slab is collected in the common tier. After accounting for all selected mass at $P$ on the test slab, the budget still has between $\epsilon$ and $(k+1)\epsilon$ left for the singleton slab, at both truth and lie. Thus both stop on the singleton slab and spend exactly $\alpha$. Only the test slab contributes false selected mass; a strict reduction there is exactly a strict utility increase.

All four arguments use admissible finite unions of intervals. They apply to either agent without symmetry. Conversely, hitting, the single-agent cap, and both inequalities suffice for a positive normalized ratio for this class at $\alpha\ge m/k$, if the cap is $m$ with $1\le m<k$. The PO and DSIC proofs in §2 apply verbatim. For the guarantee, the only nontrivial case is when truth exhausts its budget in the intermediate tier at parameter $s$. Let $v$ be the agent's selected utility and $w$ its demand length. For $t\le s$, each fiber with that agent present contributes at least one hit; the total parameter measure of such fibers is at most $v$. False selected mass is at most $m$ labels on an absent fiber and at most $k-1$ on a present one, since the latter has a hit. Beyond $s$ only common mass can be selected, contributing no false mass. Therefore

$$
\begin{aligned}
\alpha-v &\le ms+(k-1-m)v,\\
m(L-s) &\le(k-m)v,\\
w &\le kv+k(L-s)\le\frac{k^2}{m}v.
\end{aligned}
$$
When the cutoff is in the common tier both agents get $\alpha$; when the cutoff is at or after the end of the intermediate tier they each get at least $1/k$ of their demand by hitting. Consequently the guarantee over all profiles is at least $m/k^2>0$.

The solver rules out the full class in this section at the two target grid/budget pairs, not just a proposed proof method. By monotonicity of the necessary cap, it rules out the five-fiber class for every $\alpha<4/5$ and the six-fiber class for every $\alpha<2/3$. It does not rule out other grids at those budgets: neither a different number of fibers nor unequally weighted fibers are modeled. Nor does it rule out scans with multiple intermediate stages, report-dependent schedules, or mechanisms not given by fiber-prefix scans. Giving fixed priority to one agent does achieve PO and weak DSIC (lexicographically maximize that agent's utility, then the other's over the same maximizing menu); it still has ratio zero for any $\alpha<1$ on disjoint approvals where the favored agent alone can use the entire budget. Thus asymmetric **local** priorities are covered by the certificates, and plain serial priority does not answer the remaining existence question.

## 4. Encoding, proofs, and replay

For a strict table, enumerate allowable $K$'s contained in $U$, with $|K|\le m$ and a hit for each nonempty ballot. Restricting to $U$ loses nothing: labels outside $U$ contribute neither a hit nor a point of $P$. Merge choices producing the same $P$; one representative $K$ suffices. For the most general table in §3, enumerate the allowable $P$'s directly, with the cap only at profiles with an empty ballot. Ordered encodings use a separate cell for every pair; anonymous encodings share a cell with the reversed pair. Clauses select exactly one outcome per cell.

Fix an agent and an opponent report. Every chosen outcome activates its row's menu variable. For each true mask, the encoding creates threshold gates for the two integer scores $|P\cap A|$ and $-|P\setminus A|$. An activated menu outcome propagates every threshold it reaches. A truthful choice below a threshold forbids that threshold. Thus a deviation strictly improving either score is forbidden. Conversely, a feasible table extends to the auxiliary variables by activating only selected menu outcomes and the thresholds they actually meet (and extending the sequential at-most-one flags). The clauses therefore encode exactly the two inequalities, not just a necessary or sufficient fragment.

| Replayed ordered refutation | CNF variables | CNF clauses | RUP additions |
|:---|---:|---:|---:|
| $(5,3)$, strict $K$ | 15,002 | 60,344 | 3,547 |
| $(5,3)$, cap only when one ballot is empty | 16,432 | 69,484 | 3,919 |
| $(6,3)$, strict $K$ | 86,108 | 419,174 | 4,937 |
| $(6,3)$, cap only when one ballot is empty | 101,902 | 549,136 | 4,094 |

Glucose 4 generated the proofs. The independent checker reconstructs the original clauses from the model, checks each proposed clause by assuming the negation of all its literals and performing unit propagation to contradiction, and finishes at the empty clause. It ignores the solver's deletions: retaining clauses already proved valid does not invalidate RUP. The ordered refutations imply the anonymous ones, since anonymity adds a restriction. A separate direct set/bitmask audit checks every budget, hitting count, and deviation for the SAT controls without using the CNF. Exact rational slab tests exercise truncation in every tier, the PO equalities, normalized lower bounds, and multi-slab deviations; slab tests supplement rather than replace the continuum proofs.

Run the [verifier](../scripts/search_po_small_alpha.py) from the repository root:

```sh
python3 -I -B scripts/search_po_small_alpha.py --verify-only
```

It needs Python 3.10+ and its standard library only. Keep [`po_witnesses.json`](../scripts/po_witnesses.json) and [`po_certificates.json.gz`](../scripts/po_certificates.json.gz) next to the script. The former includes frozen copies of the four input tables so default replay does not read outside this directory; `--audit-source` separately audits the repository originals. Optional regeneration uses PySAT: `--search 5 3` selects ordered strict $K$; add `--anonymous`, `--relaxed` (cap all exclusive portions), or `--present-exempt` (cap only at single-agent profiles) as applicable. The original definitions and reference scan are from [`notes/bls_drop_pos_obliv.md`](../notes/bls_drop_pos_obliv.md) and [`paper/main.tex`](../paper/main.tex).
