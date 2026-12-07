# Non-Excludable Truthful Cake Sharing

**Author:** Yuanhongde Wang (王袁宏德)

A public cake-sharing rule selects one finite union of intervals from $[0,1]$. Every agent can use all of the selected cake and values the length it shares with their true approval set. This repository answers MathOverflow 386375 affirmatively and resolves which of the two extra hypotheses in Bei–Lu–Suksompong’s non-excludable impossibility is essential for two agents. [MathOverflow 386375](https://mathoverflow.net/questions/386375/function-of-two-sets)

## Results

| Result | Guarantee |
| --- | --- |
| Baseline | At budget $1/10000$, the Lean 4 construction is anonymous, gives both agents positive utility, spends strictly below budget, and makes truth a weakly dominant strategy. |
| T1 · Exact polynomial time | A fixed dyadic window tree gives the same guarantees at every budget in $(0,1)$. With rational endpoints and budget it returns rational endpoints in polynomial bit time. |
| T3 · Strict incentives | Both measure-strict and set-strict DSIC are impossible below budget one. The two strictness conditions are equivalent on this domain. |
| T4 · Utilitarian welfare | The baseline has both welfare infima zero. The buffered common-first scan guarantees $1-\eta$ of optimal utilitarian welfare for every $\eta\in(0,1)$ and has egalitarian infimum zero. |
| T4 · Egalitarian welfare | Every deterministic weak-DSIC rule has worst-case egalitarian ratio at most $\max\{2(\sqrt 2-1),2\varepsilon/(1+\varepsilon)\}<1$. The three-fiber rule has tight ratios $2/3$ utilitarian and $1/2$ egalitarian at budgets above $2/3$, and at equality under a weak budget. |
| BLS · Drop Pareto optimality | Position obliviousness and weak DSIC force normalized ratio zero at every budget below one, even without Pareto optimality. |
| BLS · Drop position obliviousness | The anonymous common/retained/residual scan is Pareto optimal and weakly DSIC, and has exact normalized ratio $1/2$ for budgets at least $2/3$. |
| Smaller budgets | Anonymous five- and six-fiber rules guarantee normalized and raw ratios of at least $1/3$ at $3/5$ and $1/4$ at $1/2$, respectively. A two-label cap is impossible for hitting DSIC tables on four or more labels; the natural two-scale composition at $4/9$ is not DSIC. |
| Multi-agent fiber-local barrier | For $n\ge3$, a measurable fiber-local rule with $k\le n+1$ cannot guarantee a positive normalized ratio below budget one. Omit-one also fails with $k=n+2$. |
| Restricted T2 and GSP | The regulated exact-support rule is anonymous, positive, and strictly within budget on all profiles. An agent whose true demand has no positive-length overlap with two opponents at once cannot gain by any unilateral report. A triple overlap defeats independent caps on exact support cells. Two agents can gain jointly even on the restricted domain. |

The T4 welfare ratios use the instance-optimal sum and minimum of the **raw** utilities. The **normalized** ratio instead divides each agent's payoff by their own total approved length before taking the minimum. Bei, Lu, and Suksompong asked whether Pareto optimality or position obliviousness could be dropped in [Section 7 of arXiv:2112.05632](https://arxiv.org/abs/2112.05632). [The published Theorem 6.2](https://doi.org/10.1007/s00355-023-01503-0) imposes both.

### Two-agent quadrant summary

All entries concern deterministic, non-excludable weak-DSIC rules, a weak budget $0<\varepsilon<1$, and the normalized egalitarian ratio. “Not required” means a condition is dropped, not negated.

| | Position oblivious | Position obliviousness not required |
| --- | --- | --- |
| **Pareto optimal** | Zero at every budget (BLS Theorem 6.2). | Exact $1/2$ for $\varepsilon\ge2/3$; positive-ratio existence is open below $2/3$. |
| **Pareto optimality not required** | Zero at every budget, by the full/full spending cap and overlap propagation. | At least $1/4$ on $[1/2,3/5)$, $1/3$ on $[3/5,2/3)$, and $1/2$ on $[2/3,1)$; positive-ratio existence is open below $1/2$. |

## Repository layout

| Path | Contents |
| --- | --- |
| [`paper/`](paper/) | [Preprint](paper/main.tex) and [bibliography](paper/references.bib). |
| [`lean/`](lean/) | [Historical baseline](lean/MO386375.lean) and [formal proofs of T3, the T4 upper bound, and the non-PO position-oblivious impossibility](lean/CakeSharingTheorems.lean). |
| [`notes/`](notes/) | Proofs for [T1](notes/t1_algorithm_and_proof.md), [restricted T2 and GSP](notes/t2_nplayer_proof.md), [T3 and T4](notes/t3_t4_theory.md), and [unrestricted T2 obstructions](notes/t2_unrestricted/t2_final_report.md). |
| [`scripts/`](scripts/) | Standard-library Python reference implementation and exact-arithmetic checks. |
| [`notes/bls_drop_po.md`](notes/bls_drop_po.md), [`scripts/verify_drop_po.py`](scripts/verify_drop_po.py) | Position-oblivious impossibility without Pareto optimality, plus exact recapture and whole-atom checks. |
| [`notes/bls_small_alpha.md`](notes/bls_small_alpha.md), [`scripts/search_kfiber.py`](scripts/search_kfiber.py), [`scripts/kfiber_witnesses.json`](scripts/kfiber_witnesses.json) | Five- and six-fiber witnesses, the 56-step cap-two obstruction, and the $4/9$ composition counterexample. |
| [`notes/bls_drop_pos_obliv.md`](notes/bls_drop_pos_obliv.md), [`scripts/search_po_truthful.py`](scripts/search_po_truthful.py), [`scripts/whole_atom_certificates.json.gz`](scripts/whole_atom_certificates.json.gz) | Pareto-optimal three-tier scan; whole-atom RUP certificates and divisible witnesses. |
| [`notes/bls_n_agents_barrier.md`](notes/bls_n_agents_barrier.md), [`scripts/search_n_fiber.py`](scripts/search_n_fiber.py) | Multi-agent fiber-local reduction and bundled RUP refutations. |
| [`docs/mo_386375_draft.md`](docs/mo_386375_draft.md) | MathOverflow 386375 answer. |

## Reproduce the checks

Run from the repository root with Python 3.

```sh
python3 -B scripts/fuzz_t1.py --seed 386375 --randomized 12000 --threshold-attempts-per-scale 30
python3 -B scripts/verify_bounds.py
python3 -B scripts/verify_drop_po.py
python3 -B scripts/search_kfiber.py --verify-only
python3 -B scripts/search_po_truthful.py
python3 -B scripts/search_n_fiber.py
python3 -B scripts/fuzz_nplayer.py --per-n 100000 --seed 386375
```

- **T1** passed 71,590 cases with zero violations, including 59,582 exhaustive five-atom cases.
- **T3 and T4** passed 625 benchmark checks, 512 local fiber profile/deviation triples, 63,383 feasible upper-bound outcome pairs, and 2,097,152 buffered-scan deviation comparisons on a finite-window surrogate.
- **T2** tested 100,000 deviations for each of $n=3,4,5$. The regulated rule had zero failures among the 72,148, 63,701, and 55,288 trials satisfying the restriction for the deviator. Across all trials it failed 14,859, 15,501, and 16,022 times, respectively. The script prints the first violating profiles and the exact triple-overlap and coalition witnesses.

- **Drop Pareto optimality:** 1,001 recapture cases; four rational grids with 91, 153, 861, and 16,471 states. Every tested sub-full whole-atom budget was UNSAT.
- **Smaller budgets:** 56 obstruction deletions; the anonymous five- and six-fiber witnesses passed 65,536 and 524,288 DSIC comparisons, respectively. The two-scale deviation raises true utility from $1/9$ to $2/9$.
- **Pareto-optimal scan:** 512 local triples, three exact slab budgets with ratio $1/2$, both plain top-up counterexamples, and five nontrivial whole-atom refutations with 9, 11, 2,594, 12, and 2,177 RUP steps.
- **Multi-agent barrier:** the two-agent control passed 896 nonidentity deviations at ratio $1/2$; the unrestricted four-label variable-cap and five-label omit-one refutations passed 3 and 767 RUP steps. See the paper for all cases.

### Lean 4

The baseline imports `OMAStatements.S_mo_386375` from Open Math Agents. Its `OMA.disproof` proves the negation of the catalog's nonexistence statement by supplying an admissible rule. The imported catalog entry provides the statement's type. The proof uses `propext`, `Classical.choice`, and `Quot.sound` and has no `sorry` placeholders. [Archived source at `a1a4c8936f99`](https://github.com/lefttosolve2/open-math-agents/blob/a1a4c8936f99bacf304c1a21e750f27998a2ef0a/proofs/mo-386375.lean)

Use a prepared Open Math Agents checkout with its Lean and Mathlib toolchain and the compiled statement module available. With the environment at the standard local path, run from this repository root.

```sh
lake --dir "$HOME/open-math-agents/.oma/formal-conjectures" env lean "$PWD/lean/MO386375.lean"
lake --dir "$HOME/open-math-agents/.oma/formal-conjectures" env lean "$PWD/lean/CakeSharingTheorems.lean"
```

The second file imports only Mathlib and prints the axiom dependencies of its public declarations. The kernel-checked results include the strict-incentive impossibilities, the universal egalitarian upper bound using the closed-form benchmark, and the position-oblivious impossibility without Pareto optimality (`position_oblivious_egalitarian_ratio_zero`).

### Build the preprint

```sh
cd paper
pdflatex -halt-on-error main.tex
bibtex main
pdflatex -halt-on-error main.tex
pdflatex -halt-on-error main.tex
```

## Citation and disclosure

Cite Yuanhongde Wang (王袁宏德), *Non-Excludable Truthful Cake Sharing Beyond Position-Obliviousness: Polynomial-Time Realization, Strictness Boundaries, and Welfare Separation*, preprint. Cite the archived Open Math Agents proof when referring to the original Lean construction.

AI tools assisted the research, implementation, and drafting. The baseline, strict-incentive impossibility, universal upper bound, and non-PO position-oblivious impossibility have Lean 4 kernel-checked proofs. The other results are presented as mathematical proofs, with exact finite checks and independently replayed refutation certificates for the stated test families.
