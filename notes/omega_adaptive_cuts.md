# 018 — Omega Lane 4: two-output cuts and weighted fibers

**The unrestricted continuum question remains open in this sprint.** The two-output LP does yield an exact, nontrivial restriction on the geometry of two actual cuts. This restriction does **not** lower the projected optimum: the tested two- and three-output profile families still admit `γ = α`. For finite fibers, strict majority is impossible at **(7,5)** and in all six unequal-width cases certified below. These are deterministic, weak-DSIC results; neither Pareto optimality nor position obliviousness is used.

We use the public, non-excludable outcome `F(A,B) ⊆ I=[0,1]`, weak budget `|F(A,B)| ≤ α`, and normalized guarantee `|F(A,B)∩A| ≥ γ|A|` (and similarly for B). This is the normalized criterion of [Bei–Lu–Suksompong](https://link.springer.com/article/10.1007/s00355-023-01503-0), not the raw egalitarian benchmark in [the paper](../paper/main.tex). The report domain is finite interval unions of positive length, with endpoints immaterial; all adaptive reports below are legal in that domain if positive. If a report has zero length, inequalities using it only as a true type are vacuous; in the saturated two-root proof the true reports used on the critical lines are positive. Full/full gives the upper bound `γ ≤ α`. The existing three-fiber rule gives `γ ≥ 1/2` for `α ≥ 2/3` under the weak budget. In particular, this work neither proves a uniform gap below α nor constructs an unrestricted rule above one half at 2/3, 3/4, or 4/5.

## 1. Two observed outcomes: exact adaptive-cut inequality

Start at a complementary pair `(L,R)`, let `Y=F(L,R)`, and then observe `Z=F(I\Y,Y)`. The following necessary inequality does not require saturation, anonymity, monotonic selection, or any welfare assumption:

```text
             |Z ∩ L| + |Y ∩ R| ≤ α.                         (1)
```

In fact, (1) holds for **any** `Z=F(C,Y)` in the same column. Write `X=F(L,Y)`. For a second agent with true report Y, reporting R yields Y itself; hence `|X∩Y| ≥ |Y|`. For a first agent with true report L, reporting C gives Z, so `|X∩L| ≥ |Z∩L|`. Budget and the exact capacity of the intersection give

```text
|Y| + |Z∩L|
  ≤ |X∩Y| + |X∩L|
  = |X| + |X∩Y∩L| − |X\(Y∪L)|
  ≤ α + |Y∩L|.
```

This is also a four-row rational LP dual: add budget at X, the two DSIC lower bounds (written with minus signs), and capacity on `Y∩L`, each with multiplier 1. The resulting left side is the nonnegative take from `R\Y`; the right side is `α−|Y∩R|−|Z∩L|`. The exact verifier checks each coefficient and shows a negative right side on the seven excluded raw corners described next. Swapping voter positions gives the companion bound `|W∩R| + |Y∩L| ≤ α` for every `W=F(Y,D)`. One cannot swap L and R in (1) while keeping the same observed Z without an extra assumption.

### Exact projection in one two-root experiment

Fix `|L|=|R|=1/2`, set `γ=α`, and observe the two roots `(L,R)→Y` and `(I\Y,Y)→Z`. Each complementary root spends α and is exactly proportional on its two ballots. Write

```text
s = |Z ∩ L ∩ (I\Y)|,         t = |Z ∩ L ∩ Y|.
```

For `1/2 ≤ α < 1`, the atom capacities and the roots alone give a rectangle:

```text
l_s = (α−1/2)(1−α) ≤ s ≤ (1−α)/2 = h_s,
l_t = (α−1/2)α     ≤ t ≤ α/2.
```

For example, the two halves have capacity `(1−α)/2` each outside Y, and the second root selects `α(1−α)` outside Y. This gives the first interval; the argument inside Y is identical. Equation (1) clips the rectangle by `s+t ≤ α/2`. The raw upper-right corner fails at all four budgets. The raw top-left corner fails for `α>1/2`. Thus a second *actual* cut is not freely placeable even though the former single-cut model was feasible. The negative dual right sides, in order of the affected corners at each budget, are `−1/4`; `−1/18, −1/6`; `−1/16, −1/8`; and `−3/50, −1/10`. These are infeasible **geometries**, not bounds on γ.

For the specified 529-profile system at each of `α ∈ {1/2,2/3,3/4,4/5}`, this is the **exact projection**. The four vertices `(l_s,l_t)`, `(h_s,l_t)`, `(l_s,α/2−l_s)`, and `(h_s,α/2−h_s)` have frozen rational witnesses. The constraints are linear in atom lengths and takes once γ is fixed. Convex combinations of the vertex witnesses therefore cover the entire clipped region. No point outside it can satisfy DSIC and budget, even if one adds more reports. This is a spatial restriction, not a strict upper bound on γ.

### LP design and results

An atom index stores membership in R, Y, Z in bits 0–2; in the three-cut tests it stores membership in the third cut V in bit 3. L is the complement of R. For each indexed profile P, variable `x[P,j]` is the selected length in atom j, not an all-or-nothing label. The model has `0 ≤ x[P,j] ≤ w[j]`, the budget inequality, both guarantee inequalities, and every unilateral incentive comparison between the included ordered profiles using the **true** ballot for scoring. At a pinned root, `x[P,j]=w[j]` on selected atoms and zero otherwise. Atom lengths have half the total on each of L and R. Slabs of the corresponding lengths, in the corresponding half, realize any rational primal witness on a fixed domain. Zero-mass atoms can be ignored; the extended blank report, if present in a vertex, imposes no extra utility requirement.

The eight-atom runs use all 15 nonempty report unions from `{L,R,Y}` and eight further tests formed from Z, its complement, intersections/unions with Y and their complements, and Z's two half-slices. The sixteen-atom runs add tests from V, its interactions with Y and Z, and V's two half-slices. Every ordered pair of these ballots is present. These are **targeted** profile sets, not all 255 or 65,535 possible masks. Because the geometric variables are unknown, the constraint `u ≥ γ|A|` would be bilinear in γ and the lengths if both were free. Instead we test the endpoint `γ=α`; an exact feasible point and full/full prove that this endpoint is the maximum.

| Observed profiles, besides the initial (L,R) | Refined atoms | Ordered profiles | Exact maximum at budgets 1/2, 2/3, 3/4, 4/5 |
|---|---:|---:|---|
| (L ∪ Y, R) | 8 | 529 | α at each |
| (L \ Y, R) | 8 | 529 | α at each |
| (I \ Y, R) | 8 | 529 | α at each |
| (I \ Y, Y) | 8 | 529 | α at each; clipped rectangle characterized above |
| (L \ Y, R) and (L, R \ Y) | 16 | 961 | α at each |
| (L \ Y, R) and (L, R \ Z) | 16 | 1024 | α at each |

These are not finite-domain substitutes for a deterministic continuum rule. Each witness describes one fortuitous geometry and one restricted domain. An additional adaptive report can split a realized cut and need not admit the same witness. Conversely, just imposing an excluded corner as a fixed parameter and finding infeasibility would not establish a bound on all mechanisms: a mechanism may realize an admissible geometry.

## 2. Fiber tests: exact refutations of a ratio above one half

Weights are positive integers w, with normalized fiber length `w_j/W` and `W=Σw_j`. The cost cap is c in integer weight units. Strict majority for a nonempty true ballot B is `2w(S∩B)>w(B)`; a finite table has ratio above one half if and only if this holds on all nonempty ballots. Outputs may keep any subset with cost **at most** c, except in the explicitly marked exactly-six subcase. That subcase does not refute a rule that sometimes spends less. Neither anonymity, Pareto optimality, nor a common tie order is assumed.

| Weights / cap | Budget | Strict-majority result | Certified obstruction |
|---|---:|---|---|
| Seven equal / 5 | 5/7 | **UNSAT**, optimum 1/2 | 112 ordered profiles, 121 checked RUP additions |
| Seven equal / 6 | 6/7 | **Exactly-six UNSAT; at-most-six undecided** | 1,202 profiles, 15,386 RUP additions for exactly six; variable-count search reached 6,000 conflicts without a verdict |
| Eight equal / 6 | 3/4 | **Undecided** | Full-domain search returned UNKNOWN at 6,000 conflicts; the {2,4,6} ballot-size restriction returned UNKNOWN at 100,003 conflicts |
| (1,2,2,3) / 6 | 3/4 | **UNSAT** | One impossible profile |
| (1,1,2,2,4) / 8 | 4/5 | **UNSAT** | 3 profiles, 1 RUP addition; elementary proof below |
| (1,1,1,2,5) / 8 | 4/5 | **UNSAT** | 8 profiles, 3 RUP additions |
| (1,1,2,3,3) / 8 | 4/5 | **UNSAT** | One impossible profile |
| (1,1,1,1,1,3) / 6 | 3/4 | **UNSAT** | 8 profiles, 8 RUP additions |
| (1,1,1,1,1,1,2) / 6 | 3/4 | **UNSAT** | 30 profiles, 43 RUP additions |

**Elementary weighted proofs.** At `(1,2,2,3)` let one voter approve the two equal 2-labels and the other approve just the 3-label. Strict majority costs at least 7. At `(1,1,2,3,3)`, let the ballots be the block of weights (1,1,2) and the two 3-labels. The first needs cost at least 3 and the second 6, exceeding 8.

At `(1,1,2,2,4)`, let P consist of the two 2-labels, let h be the 4-label, and choose one 1-label b. At `(P,{b,h})`, strict majority uniquely forces P and h at cap 8. At `(P∪{h},{b,h})`, agent 1 could report P and obtain all 8 units of their true ballot. DSIC pins the same outcome. But at `(P∪{h},{b})`, strict majority forces b and h: without h, agent 1 gets at most 4 of 8. Agent 2 with true ballot `{b,h}` can thus improve from 4 to 5 by reporting `{b}`, a contradiction.

**Certificate semantics.** The verifier reconstructs a Boolean formula from only the listed ordered profiles. Each row has one variable per eligible mask, and at least one is true. For each one-agent line, a chosen mask implies its menu flag; a menu flag implies the thresholds that it makes available to each true ballot on that line. Threshold flags imply all lesser thresholds. A chosen mask for a true ballot forbids the next higher threshold. Thus a DSIC table satisfies the formula, and any satisfying formula yields such a table by choosing any true mask in each row (every such choice is checked against all other true choices). No at-most-one condition or symmetry clause is needed. All retained proof steps are RUP: assuming the negation of each learned clause yields a unit-propagation conflict on its already verified antecedents. The checker performs propagation itself, ending with the empty clause. The certificates were found with CaDiCaL through Python-SAT and minimized to positive-hint refutations using [DRAT-trim](https://github.com/marijnheule/drat-trim); they replay without either tool.

**Lower bound for the equal cases.** The three-label Condorcet omission block from [the prior report](../notes/ultra_tight_and_n3.md) keeps two labels and guarantees exactly 1/2. Run two independent blocks and always keep the remaining label at (7,5), one block and always keep the remaining four at (7,6), and two blocks and always keep the remaining two at (8,6). Weighted scores sum across the blocks, so the blockwise DSIC inequalities and the half-share bound sum. A ballot localized in one block attains 1/2. The verifier exhaustively checks the base block and the cap arithmetic.

### Does the upper bound $1/2$ attain equality?

For $(1,1,1,1,1,1,2)/6$, always keep the weight-two label and use the Condorcet omission rule separately on two triples of unit labels. The cost is $2+2+2=6$. The two truthful block scores and the fixed label's score add, giving weak DSIC and at least half on all ballots. A minimizing ballot confined to one triple attains half. The verifier checks 16,384 ordered profiles and 4,161,536 nonidentity deviations for this weighted witness.

In three of the other models, even the **weak** half share is impossible; the strict-majority certificates alone do not establish sharpness.

- **$(1,2,2,3)/6$:** Let $a,b$ be the two labels of weight 2 and $h$ the label of weight 3. At $(\{a\},\{b,h\})$, half requires selecting $a,h$; at $(\{a,h\},\{b\})$, it requires $b,h$. At $(\{a,h\},\{b,h\})$, the two singleton withdrawals therefore force, respectively, all of $\{a,h\}$ and all of $\{b,h\}$ by DSIC. Their union costs 7, exceeding 6.
- **$(1,1,1,2,5)/8$:** Write $U$ for the three unit labels, $a$ for weight 2, and $h$ for weight 5. At $(\{a\},U\cup\{h\})$ half requires $a,h$; at $(\{a,h\},U)$ it requires $h$ and at least two unit labels. At $(\{a,h\},U\cup\{h\})$, the first agent's withdrawal to $\{a\}$ forces both $a,h$, and the second agent's withdrawal to $U$ forces utility at least 7. This costs at least 9.
- **$(1,1,2,2,4)/8$:** The verifier refutes weak half on 13 ordered profiles. Number labels from zero in the weight-vector order and encode ballots as bitmasks. The profiles are $(5,17),(5,25),(9,21),(20,8),(20,25),(24,4),(24,13),(24,21),(29,1),(29,13),(29,17),(29,21),(29,25)$. Begin with every outcome of cost at most 8 giving both ballots at least half. On each unilateral line eliminate a choice if no surviving choice at the other profile satisfies both directed DSIC comparisons. Every deletion is necessary; an empty row after 75 deletions is a contradiction. The two three-profile proofs above also replay by deletion, with 6 and 12 deletions, respectively.

For $(1,1,2,3,3)/8$ and $(1,1,1,1,1,3)/6$, the archived strict-majority proofs give upper bounds of half, but no half-attaining table is verified here. Each model's scope is whole-label fiber-local selection, not the unrestricted continuum.

### Scope of the fiber upper bounds

They also apply to measurable **fiber-local** rules that may vary with position, with an aggregate rather than local cap. Partition the cake into slabs of lengths `w_j/W` with left endpoints `s_j` and use label j at `s_j+t·w_j/W` for `t∈[0,1)`. Actual utility is the integral of the weighted local score divided by W. Fix a local unilateral deviation and realize it only on a base interval J, leaving the reports identical off J and using common outside anchors if needed. Locality cancels utility differences off J. Cake DSIC and Lebesgue differentiation imply the corresponding local DSIC inequality a.e. Similarly, localize the focal true ballot to J (only the other voter may require an outside anchor) to get `w(F_t(P)∩B) ≥ γw(B)` a.e. Intersect these conull sets over the finitely many local profiles and deviations. If `γ>1/2`, the finite refutation at cap c implies that almost every local table has some profile spending at least c+1. The measurable maximizing profile can be approximated in measure by a profile that is piecewise constant on finitely many intervals: approximate its finitely many level sets by finite interval unions, resolving overlaps deterministically. Admissible reports realize those patterns on the slabs, with arbitrarily short full-ballot anchors if needed. Thus aggregate budget is at least `(c+1)/W`. In particular, the listed impossibilities hold at `c/W` even with a position-dependent table. The argument uses variable-count refutations and does **not** apply to the exactly-six result alone, nor to a rule coupling fibers.

## Replay

From the repository root:

```sh
python3 -B scripts/verify_tight_upper.py
```

The [verifier](../scripts/verify_tight_upper.py) uses only the standard library and the [certificate bundle](../scripts/omega_tight_certificates.json.gz). It checks 40 primal LP witnesses (1,229,424 directed nonidentity DSIC comparisons) with exact arithmetic, verifies the rational four-row dual at seven excluded corners, and replays every archived finite refutation. It also checks the three weak-half obstructions and the half-attaining weighted witness above. `explore_adaptive.py` is optional SciPy research code; a raw floating-point solution is not itself a certificate. For example, run `python3 -B omega_sprint/lane4_tight_upper_bound/explore_adaptive.py --alpha 2/3 --output /path/to/scratch/trial.json three_y` with SciPy available to regenerate a primal point (the optional script checks its rational reconstruction before emitting it). No installed dependency is needed for replay.
