# Non-Excludable Truthful Cake Sharing

**Author:** Yuanhongde Wang (王袁宏德)

A public cake-sharing rule selects one finite union of intervals from $[0,1]$. Every agent can use all of the selected cake and values the length it shares with their true approval set. This repository answers MathOverflow 386375 affirmatively and studies what dominant-strategy incentive compatibility (DSIC) permits beyond pointwise positivity. [MathOverflow 386375](https://mathoverflow.net/questions/386375/function-of-two-sets)

## Results

| Result | Guarantee |
| --- | --- |
| Baseline | At budget $1/10000$, the Lean 4 construction is anonymous, gives both agents positive utility, spends strictly below budget, and makes truth a weakly dominant strategy. |
| T1 · Exact polynomial time | A fixed dyadic window tree gives the same guarantees at every budget in $(0,1)$. With rational endpoints and budget it returns rational endpoints in polynomial bit time. |
| T3 · Strict incentives | Both measure-strict and set-strict DSIC are impossible below budget one. The two strictness conditions are equivalent on this domain. |
| T4 · Utilitarian welfare | The baseline has both welfare infima zero. The buffered common-first scan guarantees $1-\eta$ of optimal utilitarian welfare for every $\eta\in(0,1)$ and has egalitarian infimum zero. |
| T4 · Egalitarian welfare | Every deterministic weak-DSIC rule has worst-case egalitarian ratio at most $\max\{2(\sqrt 2-1),2\varepsilon/(1+\varepsilon)\}<1$. The three-fiber rule has tight ratios $2/3$ utilitarian and $1/2$ egalitarian at budgets above $2/3$, and at equality under a weak budget. |
| Restricted T2 and GSP | The regulated exact-support rule is anonymous, positive, and strictly within budget on all profiles. An agent whose true demand has no positive-length overlap with two opponents at once cannot gain by any unilateral report. A triple overlap defeats independent caps on exact support cells. Two agents can gain jointly even on the restricted domain. |

Here the welfare ratios use the instance-optimal sum and minimum of the raw utilities. Bei, Lu, and Suksompong's Definition 4.1 instead normalizes each utility by the agent's total approved length. Their Theorem 6.2 imposes position obliviousness and Pareto optimality together with truthfulness. [AAAI 2022](https://doi.org/10.1609/aaai.v36i5.20408) · [Social Choice and Welfare](https://doi.org/10.1007/s00355-023-01503-0)

## Repository layout

| Path | Contents |
| --- | --- |
| [`paper/`](paper/) | [Preprint](paper/main.tex) and [bibliography](paper/references.bib). |
| [`lean/`](lean/) | [Historical baseline](lean/MO386375.lean) and [formal proofs of T3 and the T4 upper bound](lean/CakeSharingTheorems.lean). |
| [`notes/`](notes/) | Proofs for [T1](notes/t1_algorithm_and_proof.md), [restricted T2 and GSP](notes/t2_nplayer_proof.md), [T3 and T4](notes/t3_t4_theory.md), and [unrestricted T2 obstructions](notes/t2_unrestricted/t2_final_report.md). |
| [`scripts/`](scripts/) | Standard-library Python reference implementation and exact-arithmetic checks. |
| [`docs/mo_386375_draft.md`](docs/mo_386375_draft.md) | MathOverflow 386375 answer. |

## Reproduce the checks

Run from the repository root with Python 3.

```sh
python3 -B scripts/fuzz_t1.py --seed 386375 --randomized 12000 --threshold-attempts-per-scale 30
python3 -B scripts/verify_bounds.py
python3 -B scripts/fuzz_nplayer.py --per-n 100000 --seed 386375
```

- **T1** passed 71,590 cases with zero violations, including 59,582 exhaustive five-atom cases.
- **T3 and T4** passed 625 benchmark checks, 512 local fiber profile/deviation triples, 63,383 feasible upper-bound outcome pairs, and 2,097,152 buffered-scan deviation comparisons on a finite-window surrogate.
- **T2** tested 100,000 deviations for each of $n=3,4,5$. The regulated rule had zero failures among the 72,148, 63,701, and 55,288 trials satisfying the restriction for the deviator. Across all trials it failed 14,859, 15,501, and 16,022 times, respectively. The script prints the first violating profiles and the exact triple-overlap and coalition witnesses.

### Lean 4

The baseline imports `OMAStatements.S_mo_386375` from Open Math Agents. Its `OMA.disproof` proves the negation of the catalog's nonexistence statement by supplying an admissible rule. The imported catalog entry provides the statement's type. The proof uses `propext`, `Classical.choice`, and `Quot.sound` and has no `sorry` placeholders. [Archived source at `a1a4c8936f99`](https://github.com/lefttosolve2/open-math-agents/blob/a1a4c8936f99bacf304c1a21e750f27998a2ef0a/proofs/mo-386375.lean)

Use a prepared Open Math Agents checkout with its Lean and Mathlib toolchain and the compiled statement module available. With the environment at the standard local path, run from this repository root.

```sh
lake --dir "$HOME/open-math-agents/.oma/formal-conjectures" env lean "$PWD/lean/MO386375.lean"
lake --dir "$HOME/open-math-agents/.oma/formal-conjectures" env lean "$PWD/lean/CakeSharingTheorems.lean"
```

The second file imports only Mathlib and prints the axiom dependencies of its public declarations. It formalizes the two strict-incentive impossibilities and the universal egalitarian upper bound using the closed-form benchmark.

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

AI tools assisted the research, implementation, and drafting. The baseline, strict-incentive impossibility, and universal upper bound have Lean proofs. The other results are presented as mathematical proofs, with exact finite checks for the stated test families.
