# 006 — Dropping position obliviousness in two-agent cake sharing

**Answer.** Yes for every budget `2/3 ≤ α < 1`: the deterministic public mechanism below is weakly DSIC and Pareto optimal and has **exact normalized egalitarian ratio 1/2**. It is anonymous but not position oblivious. Its outputs are finite interval unions. The same construction is truthful and Pareto optimal below `2/3`, but has ratio zero there. **Existence for `0 < α < 2/3` remains open in this report.** The whole-atom impossibilities below are finite-model results, not continuum impossibilities.

We use the normalization in [Bei–Lu–Suksompong, *Truthful Cake Sharing*, arXiv:2112.05632, §§4 and 6](https://arxiv.org/pdf/2112.05632): divide each utility by that agent's own demand length. Their Theorem 6.2 retains position obliviousness. The local rule comes from the repository's three-fiber construction in [`paper/main.tex`](../paper/main.tex) and [`notes/t3_t4_theory.md`](../notes/t3_t4_theory.md); the new step is a global **common / retained / residual** scan. The repository's T4 approximation relative to the instance's optimal unnormalized minimum is a different benchmark.

## 1. Local ordinal rule and its two inequalities

Write a fiber as the three labels `0,1,2` for the points `t,t+1/3,t+2/3`, with `0 ≤ t < 1/3`. Local approvals are arbitrary subsets of the labels, including the empty set. Write `K(A,B)` for the two labels retained by the following omission rule. An acceptable omission is any label a voter does not approve. Let `S,T` be the two acceptable-omission sets. Use the cycle in which `j+1 (mod 3)` beats `j`.

1. If `S∩T` is nonempty, omit its least label.
2. Otherwise, if either set is empty, omit the least label in the union, with default 0 if the union is empty.
3. For disjoint nonempty singleton sets, omit the winner of their cycle contest. For disjoint sets of sizes one and two, omit the label beating the singleton's label.

**Local truthfulness.** An empty or full acceptable-omission ballot is indifferent. An acceptable set of size two always obtains an acceptable omission: if there is no intersection and the opponent is nonempty, the opponent is a singleton, so rule 3 applies. A singleton acceptable set `{i}` wins against an empty ballot or one containing `i`. Against a two-label set missing `i`, no report can produce `i`: any ballot intersecting that two-label set selects in it, and otherwise the ballot is empty or `{i}`, which still selects in it. Against singleton `{j}`, the only attainable omissions are `j` and the successor of `j` in the cycle: this follows by inspecting the intersection, empty, singleton and two-label cases. Truth obtains `i` whenever `i` is attainable. Thus, for any local true approval `A`, fixed opponent `B`, and local report `R`, `|K(A,B)∩A| ≥ |K(R,B)∩A|`. The rule is symmetric. It omits an unapproved label if one exists, and otherwise a singly approved label if one exists. It gives every singleton approval its sole label, and every two- or three-label approval at least half of its labels.

Define three nested stages on each fiber:

```
C(R,B) = R ∩ B
P(R,B) = C(R,B) ∪ ((R ∪ B) ∩ K(R,B))
U(R,B) = R ∪ B
```

For every stage `D ∈ {∅, C, P, U}`, every true local approval `A`, and every `R,B`, we have
[
 |D(A,B)\cap A|\ge |D(R,B)\cap A|,
 \qquad
 |D(A,B)\setminus A|\le |D(R,B)\setminus A|.                 \tag{1}
]
The second inequality compares the amount of selected cake the agent **does not** value.

**Proof of (1).** For the empty stage both sides are zero. For `C` the truthful set is all true common labels and contains no false label. For `U`, truth contains all true approvals and its false labels are exactly `B\A`, a subset of the false labels in the deviating union. For `P`, first consider utility. Except for the both-full case, the rule retains all common labels, so at this stage only unapproved retained labels are removed. At truth such removals do not change the agent's utility, and at a deviation they can only decrease it. Local truthfulness then gives the first inequality. If truth is both-full, it has all true labels; if only the deviation is both-full, then the fixed opponent is full and truth contains every true approval as a common label.

For the second inequality for `P`, let `F=B\A`. Every `P` contains the reported union with at most one label removed, so it contains at least `|F|−1` false labels. If truth omits a label of `F`, this is already enough. Otherwise truth includes exactly `|F|` false labels. To have fewer than that, the deviation must omit a label of `F` and can add no false label outside `B`. A label from the union is omitted only if the union is full. The deviating union is therefore full; since all reported labels outside `B` are true, the truthful union is full too. If truth is both-full, there is no false label to drop. The deviation cannot be both-full either, since that would omit no label from `P`. Thus both stage outputs have exactly two labels. Fewer false labels at the deviation now means strictly more true labels, contrary to the first inequality. This proves (1). The checker independently enumerates all 512 ordered triples `(A,B,R)` and all stages.

## 2. Continuum mechanism and proof

For a pair of reports, sweep these three disjoint tiers **in this order**, scanning the fiber parameter `t` from 0 to 1/3 afresh in each tier:

1. all common cake `C`;
2. the already-retained approved cake not yet selected, `P\C`;
3. the remaining approved cake, `U\P`.

At any scan cutoff, take all points in that tier on fibers up to the cutoff, along with every earlier tier. Stop at the first cutoff whose accumulated measure equals `α`, or take the entire reported union if it fits. The cutoff length as a function of the scan parameter is continuous and nondecreasing; during a tier it is the integral of a step function taking values from 0 to 3. Report endpoints and their translations partition the parameter domain into finitely many constant-ballot intervals. Hence these stages and the one cutoff produce a finite union of intervals, up to endpoints. Take the closures of positive-length components for a canonical available output. All utilities and budget statements are measured by length, so this convention does not change them. The output lies in the reported union up to null sets. For each nonempty profile it has positive total length, and it is deterministic and symmetric in the two reports.

**Pareto optimality for every α.** For reports `A,B`, let `c=|A∩B|` and `u=|A∪B|`. For any feasible output `Y`, its total utility is
[
 |Y\cap A|+|Y\cap B|=|Y\cap(A\cup B)|+|Y\cap(A\cap B)|
 \le \min(\alpha,u)+\min(\alpha,c).
]
The scan attains both bounds: it spends on approved cake alone and visits common first. No allocation can weakly improve both utilities and strictly improve either. In both finite models this is also an **if-and-only-if** test for PO. If the common bound is not attained, add available common mass using slack, or replace an equal amount of exclusive or unvalued mass by common mass. The replacement leaves both agents no worse off and improves at least one. If the union bound is not attained, add available approved mass with slack or replace unvalued mass by approved mass. These steps work in whole-atom units when outputs are integral.

**Weak DSIC for every α.** Fix the true `A` and the opponent `B`. Compare truthful and deviating scans at the *same* parameter in the *same* tier. On each fiber they are at the same one of the four stages in (1), even if their total used budget is different. Integrating (1), truthful cumulative utility is no lower, and truthful cumulative selected mass outside `A` is no greater. Let `s` be the truthful final cutoff and `s'` the deviating final cutoff, in the common scan order. If `s' ≤ s`, monotonicity of truthful cumulative utility and the first inequality at `s'` prove DSIC. If `s' > s` and the truthful union fits, truth already gives `|A|`. Otherwise truth spends `α`, and its selected mass outside `A` at `s` is no more than at `s'`, which in turn is no more than the deviating mass outside `A` at `s'`. Subtraction from the full truthful budget and the at-most-full deviating budget proves DSIC. This comparison permits deviations across arbitrarily many fibers, including arbitrary additions and withdrawals together.

**Normalized guarantee for α ≥ 2/3.** For the actual reports let `H` be the union of the original two retained points per fiber, restricted to the approved union. Then `|H| ≤ 2/3` and local retention guarantees `|H∩A| ≥ |A|/2` and the analogous inequality for `B`. Put `z=|C\H|`. By the end of the second tier the scan has considered `H∪C`, of length `|H|+z`. If common alone meets the budget, both utilities equal `α`, giving normalized ratios at least `α ≥ 2/3`. Otherwise every common point is selected. The scan can discard at most `max(0,|H|+z−α) ≤ z` from `H`, and both agents gain the full new common measure `z`. Neither utility is below its utility from `H`. Thus both normalized ratios are at least `1/2`.

**Sharpness and explicit failure of position obliviousness.** Choose `0<h<1−α` and reserve the last fiber-parameter interval of length `h`. Earlier on, the first agent approves nothing and the second approves all three labels. On the late interval let the first approve `{0,1}` and the second `{1,2}`. The union is full, and exactly two approved labels are kept on each fiber of the baseline. Late, label 0 is omitted because 0 beats 2. The third tier only needs `α−2/3 < 1/3−h`, so none of it reaches the late interval. Agent 1 therefore gets exactly `h` out of `2h`. Swapping the two late ballots alone preserves the measures of both singleton-support cells and of the common cell, but gives agent 1 both of its late labels. Hence the mechanism is not position oblivious for any of these budgets.

**What happens below 2/3.** Choose `s∈(α/2,1/3)`. Agent 2 alone approves all three labels in `[0,s)` of parameter space; agent 1 approves only label 0 in `(s,1/3)`. There is no common cake; the earlier retained cake from agent 2 has length `2s>α`. The scan stops before giving agent 1 any utility. This disproves smaller-budget positivity **for this mechanism only**.

## 3. Why plain physical left-to-right top-up does not work

Use equal parameter slabs and label atom `(g,j)` by bit `3g+j`, where `g` is the slab and `j∈{0,1,2}` is the label. Physical order is label first, then slab. Plain top-up removes unapproved cake from the fiber outcome and fills from the remaining reported union using that physical order.

- **PO failure:** with two slabs, budget four atoms, and masks `(15,23)`, the first fiber has three common atoms and the second has two exclusive atoms. The four retained, approved atoms already fill the budget. Outcome mask `30` gives `(3,3)`; feasible mask `15` gives `(4,3)`.
- **Truthfulness failure:** with three slabs, budget six atoms, and masks `(120,7)`, agent 1 can report `121`. At truth, agent 2 is full on the first fiber, agent 1 is full on the second fiber and wants just label 0 on the third. The single top-up atom is the omitted label 0 in the first fiber, not valued by agent 1. The lie adds just that atom as a false approval, keeping it in the baseline and moving the first fiber's omission to label 1. The top-up now takes the omitted label 0 in the second fiber. Masks `119→125` give true agent-1 utility `3→4` atoms. Both examples embed directly on the continuum at `α=2/3`: their atom masses are respectively `1/6` and `1/9`, and physical prefix top-up takes the same entire atoms.

The successful scan differs in two ways: it exhausts common cake before exclusives, and its cutoff order is by parameter *within* each tier, not physical position across incomplete fibers.

## 4. Exact finite results

All ordered pairs of nonempty report masks and all nonempty deviations were included. No anonymity or position-obliviousness constraint was imposed. Units in this section are whole atoms or individual atom lengths. Each SAT whole-atom witness has measured normalized ratio `1/2`; the displayed fractions in the last column are the **verified achieved**, not optimized, divisible ratios.

| Atoms `m` | Budgets `b` (in order) | Whole atoms | Divisible atoms (achieved ratio) |
|---:|:---|:---|:---|
| 3 | 1, 2 | UNSAT, SAT | 1/4, 1/2 |
| 4 | 1, 2, 3 | UNSAT, UNSAT, SAT | 1/6, 1/2, 1/2 |
| 5 | 1, 2, 3, 4 | UNSAT, UNSAT, UNSAT, SAT | 1/8, 1/3, 1/2, 1/2 |
| 6 | 1, 2, 3, 4, 5 | UNSAT, UNSAT, UNSAT, SAT, SAT | 1/10, 1/4, 1/2, 1/2, 1/2 |

**Whole-atom obstructions (certificate proofs).** At `b=1`, disjoint singleton reports require two distinct atoms for positivity, impossible. For the other UNSAT entries, the companion file contains finite propositional proofs; their semantics and a self-contained checker are as follows.

1. We may restrict every output to the reported union: deletion outside the reported union leaves every truthful-profile utility unchanged and can only weaken deviations. For each profile `p=(a,d)`, enumerate every subset of its union that satisfies the budget, both PO count equalities from §2, and intersects both reports. Introduce a Boolean `v(p,x)` per such subset `x`. Require one by a disjunction, and at most one by clauses `¬v(p,x)∨¬v(p,y)`. If a profile has no choices the system is inconsistent.
2. Fix an agent, its true subset `t`, and its opponent. For each alternative profile `q` with the other agent unchanged and for each outcome `y` at `q` giving utility to `t` at least `k`, include
[
 \neg v(q,y)\;\lor\!\bigvee_{x:\ |x\cap t|\ge k}v(p,x).
]
The thresholds are integers from one above the minimum possible utility at the truthful profile through `min(b,|t|)`; any omitted lower threshold holds automatically. These clauses are necessary by DSIC. They are sufficient because a strictly profitable integral deviation crosses at least one such threshold. Consequently a mechanism would give a satisfying assignment, and conversely.
3. Each UNSAT certificate is an ordered list of clauses ending in the empty clause. To check a proposed clause, assume the negations of its literals, then propagate unit clauses against the original clauses and previously checked clauses until finding a contradiction. Unit propagation is sound: if all but one literal in a clause are false, the last must be true in every satisfying assignment. Thus each checked clause is implied; the final empty clause proves unsatisfiability. The supplied Python verifier reconstructs all initial clauses from `m,b` and checks each proof addition by this rule using watched literals. The nontrivial certificates have **9, 11, 2594, 12, 2177** checked additions for `(4,2), (5,2), (5,3), (6,2), (6,3)` respectively. Glucose can regenerate them, but is not needed or trusted for replay. SAT certificates are checked against the same clauses and then exhaustively checked again at the utility level.

**Divisible atoms (construction for all finite m and b).** A priority dictatorship lexicographically maximizes first its first agent's utility, then the other's. The first agent gets its feasibility upper bound, so cannot improve by a lie. With that agent fixed, its maximizing feasible menu is independent of the second agent's report; the second agent maximizes its own utility over that menu by reporting truthfully. Thus either priority order is DSIC and PO. Average the two output vectors coordinate by coordinate, not by reporting a lottery. On the finite divisible domain the result is feasible and deterministic; utilities are linear in the fractions even on deviations, so the averaged inequalities give DSIC. Both priority outcomes attain the two PO equalities, so their average attains them too. Each agent of size `w` gets at least `min(b,w)/2`, hence normalized ratio at least `b/(2m)>0`. The checker verifies budget, PO, positivity, and every deviation with exact `Fraction` arithmetic.

**Why the divisible construction cannot simply be purified with the same truthful utility vector.** Take the two agents' true types to be complementary halves of the cake. The average of the two priority dictatorships gives each `α/2`. Suppose a deterministic public implementation realizes these averaged utilities at every profile, and call its output at the halves `Y`. Since `|Y|=α`, agent 2 with true type `B'=B∪Y` can get `α` by reporting the original half `B`. At `(A,B')`, the agent-2-first dictatorship gives agent 2 `α`, but the agent-1-first dictatorship gives agent 2 only `α/2 + max(0,α−1/2) < α`: it maximizes the common take `α/2` and uses `min(α,1/2)` on agent 1. The average is strictly below `α`, a profitable deviation. Thus exact utility-preserving purification is not DSIC; the continuum construction in §2 uses a different utility vector.

## 5. Reproduction and remaining question

Use [`search_po_truthful.py`](../scripts/search_po_truthful.py).

From the repository root:

```sh
python3 -B scripts/search_po_truthful.py
```

Default replay is standard-library-only (Python 3.10+). Leave [`whole_atom_certificates.json.gz`](../scripts/whole_atom_certificates.json.gz) beside the script. Optional `--regenerate-certificates` uses `python-sat` to search again; optional `--mode lp --case 4 2` uses `z3-solver` to search the divisible linear system with rational coefficients and strict positivity constraints. The optional LP can return UNKNOWN on timeout; the default uses a verified rational witness instead. The program also verifies the continuum prefix on two equal parameter slabs, including a genuinely fractional cutoff, and reproduces both counterexamples to plain top-up. The continuum theorem follows from §2, not from sampling these slabs.

No finite obstruction here rules out a deterministic interval-output rule below `2/3`: restriction to equal-atom input reports still permits cutting atoms, and the divided model is feasible at every tested budget. Establishing or excluding a positive normalized ratio on the full domain for those budgets is a separate question.
