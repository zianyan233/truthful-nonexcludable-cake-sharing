# Non-Excludable Truthful Cake Sharing

<!-- ZENODO_DOI_BADGE_PLACEHOLDER: replace after Zenodo Release mints DOI, e.g.:
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.XXXXXXX.svg)](https://doi.org/10.5281/zenodo.XXXXXXX)
-->

**Author:** Yuanhongde Wang (王袁宏德) · ORCID: [`0009-0002-0915-1481`](https://orcid.org/0009-0002-0915-1481)

A public cake-sharing rule selects one finite union of intervals from $[0,1]$. Every agent can use all of the selected cake and values the length it shares with their true approval set. This repository answers MathOverflow 386375 affirmatively and resolves which of the two extra hypotheses in Bei–Lu–Suksompong’s non-excludable impossibility is essential for two agents. [MathOverflow 386375](https://mathoverflow.net/questions/386375/function-of-two-sets)

## Results

**v2.0 breakthrough.** An [anonymous seven-fiber rule](scripts/final_upper_certs/7-anonymous.json.gz) keeping **at most six** fibers achieves exact normalized egalitarian ratio **$2/3$** on unrestricted continuum reports. Under a weak budget, $\gamma(\varepsilon)\in[2/3,\varepsilon]$ for $\varepsilon\in[6/7,1)$. Whether the full/full upper bound $\gamma(\varepsilon)\le\varepsilon$ is tight remains open.

| Result | Guarantee |
| --- | --- |
| Baseline | At budget $1/10000$, the Lean 4 construction is anonymous, gives both agents positive utility, spends strictly below budget, and makes truth a weakly dominant strategy. |
| T1 · Exact polynomial time | A fixed dyadic window tree gives the same guarantees at every budget in $(0,1)$. With rational endpoints and budget it returns rational endpoints in polynomial bit time. |
| T3 · Strict incentives | Both measure-strict and set-strict DSIC are impossible below budget one. The two strictness conditions are equivalent on this domain. |
| T4 · Utilitarian welfare | The baseline has both welfare infima zero. The buffered common-first scan guarantees $1-\eta$ of optimal utilitarian welfare for every $\eta\in(0,1)$ and has egalitarian infimum zero. |
| T4 · Egalitarian welfare | Every deterministic weak-DSIC rule has worst-case egalitarian ratio at most $\max\{2(\sqrt 2-1),2\varepsilon/(1+\varepsilon)\}<1$. The three-fiber rule has tight ratios $2/3$ utilitarian and $1/2$ egalitarian at budgets above $2/3$, and at equality under a weak budget. |
| BLS · Drop Pareto optimality | Position obliviousness and weak DSIC force normalized ratio zero at every budget below one, even without Pareto optimality. |
| BLS · Drop position obliviousness | The anonymous common/retained/residual scan is Pareto optimal and weakly DSIC, and has exact normalized ratio $1/2$ for budgets at least $2/3$. |
| Three-tier PO scan limits | Hitting, a cap when one ballot is empty, and both local incentive inequalities characterize positive weakly DSIC scans of this form. No such scan works on five equal fibers below $4/5$ or six below $2/3$. |
| Finite PO prefix ladders | The Horizon Lemma and seven LRAT refutations rule out any finite number of nested parameter-prefix tiers with both stage inequalities on the tested grids at their stated budgets. Report-independent exclusive priorities have normalized infimum zero for every budget below one. Any predetermined finite family of reports can nevertheless be served at share at least $\varepsilon$ by a PO weak-DSIC scan adapted to that family. |
| Smaller budgets | The anonymous seven-fiber rule has exact normalized and raw egalitarian ratios $1/6$ at $3/7$. Anonymous five- and six-fiber rules guarantee at least $1/3$ at $3/5$ and $1/4$ at $1/2$. The Restriction Lemma and the $(4,2)$ LRAT proof give $k_{\max}(2)=3$. The [ordered cap-three word selector](scripts/final_small_alpha/word-template-5-3.json) gives share at least $1/5$ at $3/k\to0$ if all truthful reports and deviations approve at most five labels per fiber. Full-domain $(8,3)$ returned **UNKNOWN** in both modes, and none of the four continuum candidates survived 100,800 exact trials. |
| PO below $2/3$ | Ten arbitrary-rule whole-fiber LRAT refutations (including at $1/2$, $3/5$ and $4/7$) assume no prefix ladder. All 14 divisible cases have SAT witnesses and explicit seeds; the seeds attain the finite endpoint $\gamma=\varepsilon$ (the $1/3$ CDCL witness itself gives $1/6$); all 15 adaptive LPs attain that endpoint too. The tested interval seed lifts have zero-share global profiles. A two-profile trap rules out exactly matching uniform fractional benchmark utilities, not arbitrary continuum PO plus weak DSIC and positive normalized share below $2/3$. |
| Recursion and Fano obstructions | A support-only block gate cannot drop an approved block under weak DSIC and positivity. The depth-two compositions at $4/9$ and $9/49$ are manipulable, and Fano/projective-line triples cannot implement a hitting cap-three table. The $(8,3)$ and $(9,4)$ SAT witnesses guarantee $1/3$ only on sizes $\{1,2,3\}$. |
| Sharp half shares | The normalized ratio $1/2$ is sharp at caps $(4,3),(5,4),(6,4),(6,5)$. No measurable fiber-local rule on four, five, or six equal fibers beats $1/2$ below budget one. |
| Seven fibers and weighted optima | With **at most six** kept, the exact optimum is $2/3$ both anonymously and in the ordered class. The separate [nonanonymous witness](scripts/final_upper_certs/7-ordered.json.gz) gives $3/5$; [155 RUP additions](scripts/final_upper_certs/7-upper-rup.json.gz) exclude $5/7$ even without anonymity. Half remains sharp for $(7,5)$ and **exactly** six of seven. With integer weights and the cap after the slash, $(1,1,2,3,3)/8$ has optimum $0$ (300 additions) and $(1,1,1,1,1,3)/6$ has optimum $1/3$ (24,352 additions exclude even weak half). |
| Adaptive cuts | For $Y_S=f(S,I\setminus S)$ and $X=f(C,I\setminus D)$, the sum $\lvert Y_D\cap C\rvert+\lvert Y_C\cap(I\setminus D)\rvert$ is at most $\varepsilon+\lvert C\setminus D\rvert-\lvert X\cap(D\setminus C)\rvert$. Geometric exclusions do not improve the unrestricted upper bound: 105 exact rational LP witnesses attain $\gamma=\varepsilon$ in their respective fixed or adaptive cut models. |
| Multi-agent fiber-local barrier | For $n\ge3$, measurable equal-offset fiber-local rules need $\varepsilon\ge\min(k,n+3)/k$ under anonymity for a positive normalized ratio. Six-label cap-five RUP proofs cover $\{1,2,4\}$, $\{1,3,4\}$, $\{1,2,3,4\}$ and $\{1,\ldots,5\}$. Without anonymity the bound remains $\min(k,n+2)/k$ and ordered six-label feasibility is open. |
| Single-interval T2 | An anonymous matching-rank rule for three agents spends at most $3/m<\varepsilon$ for $m>3/\varepsilon$ and guarantees share at least $1/m$. Single-interval true types have weak DSIC against any finite-union lie and arbitrary opposing reports. For $n$ agents use $m>n/\varepsilon$ and spend at most $n/m$. Two-component true types can manipulate this rule. |
| Three-agent Omega barriers | Multiplicity-only shared selection plus singleton gifts can miss an agent; only-if-missed rescue can be manipulated by withdrawing one of two intervals. At six labels and cap five, normalization and two RUP refutations force any full-domain hitting table to keep at most four at some full-union profile. Six restricted-domain SAT witnesses do not settle the variable-cap full-domain case. |
| Restricted T2 and GSP | The regulated exact-support rule is anonymous, positive, and strictly within budget on all profiles. An agent whose true demand has no positive-length overlap with two opponents at once cannot gain by any unilateral report. A triple overlap defeats independent caps on exact support cells. Two agents can gain jointly even on the restricted domain. |

The T4 welfare ratios use the instance-optimal sum and minimum of the **raw** utilities. The **normalized** ratio instead divides each agent's payoff by their own total approved length before taking the minimum. Bei, Lu, and Suksompong asked whether Pareto optimality or position obliviousness could be dropped in [Section 7 of arXiv:2112.05632](https://arxiv.org/abs/2112.05632). [The published Theorem 6.2](https://doi.org/10.1007/s00355-023-01503-0) imposes both.

### Two-agent quadrant summary

All entries concern deterministic, non-excludable weak-DSIC rules, a weak budget $0<\varepsilon<1$, and the normalized egalitarian ratio. “Not required” means a condition is dropped, not negated.

| | Position oblivious | Position obliviousness not required |
| --- | --- | --- |
| **Pareto optimal** | Zero at every budget (BLS Theorem 6.2). | Exact $1/2$ for $\varepsilon\ge2/3$; positive-ratio existence is open below $2/3$ outside the excluded prefix ladders and fixed exclusive priorities. |
| **Pareto optimality not required** | Zero at every budget, by the full/full spending cap and overlap propagation. | At least $1/6$ on $[3/7,1/2)$, $1/4$ on $[1/2,3/5)$, $1/3$ on $[3/5,2/3)$, $1/2$ on $[2/3,6/7)$, and $2/3$ on $[6/7,1)$; positive-ratio existence is open below $3/7$. |

The unrestricted normalized optimum is not known to be strictly below $\varepsilon$; in particular, beating $1/2$ at $3/4$ or $4/5$ remains open. For $n\ge3$, the strict-budget single-interval problem is resolved, but unrestricted T2 on arbitrary finite-union true types is open. The anonymous measurable equal-offset fiber-local obstruction excludes $k\le n+3$ below budget one for a positive normalized guarantee; the ordered cutoff is $k\le n+2$. Neither cutoff rules out all larger grids or rules that couple fibers.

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
| [`notes/ultra_below_half.md`](notes/ultra_below_half.md), [verifier](scripts/search_below_half.py), [seven-fiber witness](scripts/witness-7-3-anonymous.json), [RUP/LRAT bundle](scripts/below_half_certs/) | Anonymous rule at budget $3/7$, equivariance obstructions, and a weighted anonymous refutation. |
| [`notes/ultra_po_below_23.md`](notes/ultra_po_below_23.md), [verifier](scripts/search_po_small_alpha.py), [witnesses](scripts/po_witnesses.json), [certificates](scripts/po_certificates.json.gz) | Five- and six-fiber prefix-scan limits, exact manipulation traces, and positive PO controls. |
| [`notes/ultra_tight_and_n3.md`](notes/ultra_tight_and_n3.md), [verifier](scripts/verify_tight_and_n3.py), [proofs](scripts/tight_n3_proofs.json.gz), [witnesses](scripts/tight_n3_witnesses.json.gz) | Sharp half shares for tested fibers and the variable-cap five-label obstruction for three agents. |
| [`notes/omega_any_alpha.md`](notes/omega_any_alpha.md), [`scripts/verify_any_alpha.py`](scripts/verify_any_alpha.py) | Support-only block gates, Fano/projective lines, and restricted $(8,3)$ and $(9,4)$ witnesses. |
| [`notes/omega_po_ladder.md`](notes/omega_po_ladder.md), [`scripts/verify_po_below_23.py`](scripts/verify_po_below_23.py) | Horizon Lemma, seven one-sided LRAT proofs, window counterprofiles, and finite-profile controls. |
| [`notes/omega_n3_barriers.md`](notes/omega_n3_barriers.md), [`scripts/verify_n3_omega.py`](scripts/verify_n3_omega.py) | Two mechanism-class counterexamples, the exact fuzzer, six restricted witnesses, and two RUP refutations. |
| [`notes/omega_adaptive_cuts.md`](notes/omega_adaptive_cuts.md), [`scripts/verify_tight_upper.py`](scripts/verify_tight_upper.py) | Two-output duals, rational primal witnesses, and equal and weighted strict-majority refutations. |
| [Small-budget frontier](notes/final_small_alpha.md), [verifier](scripts/verify_small_alpha.py), [inputs](scripts/final_small_alpha/) | Restriction Lemma, cap-two LRAT, bounded-ballot word selectors and exact continuum counterexamples. |
| [PO trapping](notes/final_po_trapping.md), [verifier](scripts/verify_po_trapping.py), [inputs](scripts/final_po_certs/) | Whole-fiber LRAT, divisible witnesses, one-anchor LPs and the fractional-utility trap. |
| [Multi-agent frontier](notes/final_n3_breakthrough.md), [verifier](scripts/verify_n3_final.py), [inputs](scripts/final_n3_evidence/) | Anonymous six-label cap-five refutations and the single-interval matching-rank mechanism. |
| [Upper frontier](notes/final_upper_bound.md), [verifier](scripts/verify_upper_final.py), [inputs](scripts/final_upper_certs/) | Seven-fiber two-thirds rule, exact weighted optima and adaptive cuts. |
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
python3 -B scripts/search_below_half.py --verify-only
python3 -B scripts/search_po_small_alpha.py --verify-only
python3 -B scripts/verify_tight_and_n3.py
python3 -B scripts/verify_any_alpha.py
python3 -B scripts/verify_po_below_23.py
python3 -B scripts/verify_n3_omega.py
python3 -B scripts/verify_tight_upper.py
python3 -B scripts/fuzz_nplayer.py --per-n 100000 --seed 386375
```

- **T1** passed 71,590 cases with zero violations, including 59,582 exhaustive five-atom cases.
- **T3 and T4** passed 625 benchmark checks, 512 local fiber profile/deviation triples, 63,383 feasible upper-bound outcome pairs, and 2,097,152 buffered-scan deviation comparisons on a finite-window surrogate.
- **T2** tested 100,000 deviations for each of $n=3,4,5$. The regulated rule had zero failures among the 72,148, 63,701, and 55,288 trials satisfying the restriction for the deviator. Across all trials it failed 14,859, 15,501, and 16,022 times, respectively. The script prints the first violating profiles and the exact triple-overlap and coalition witnesses.

- **Drop Pareto optimality:** 1,001 recapture cases; four rational grids with 91, 153, 861, and 16,471 states. Every tested sub-full whole-atom budget was UNSAT.
- **Smaller budgets:** 56 obstruction deletions; the anonymous five- and six-fiber witnesses passed 65,536 and 524,288 DSIC comparisons, respectively. The two-scale deviation raises true utility from $1/9$ to $2/9$.
- **Pareto-optimal scan:** 512 local triples, three exact slab budgets with ratio $1/2$, both plain top-up counterexamples, and five nontrivial whole-atom refutations with 9, 11, 2,594, 12, and 2,177 RUP steps.
- **Multi-agent barrier:** the two-agent control passed 896 nonidentity deviations at ratio $1/2$; the unrestricted four-label variable-cap and five-label omit-one refutations passed 3 and 767 RUP steps. See the paper for all cases.

- **Below one half:** 4,194,304 DSIC inequalities and 32,512 positivity checks for the anonymous seven-fiber witness; 16 two-addition equivariance refutations and a 396-addition weighted LRAT refutation.
- **Small-budget PO scans:** 16 exact continuum manipulation traces; ordered refutations with 3,547 and 3,919 RUP additions on five fibers and 4,937 and 4,094 on six. The four- and five-fiber positive controls cover both anonymous and ordered tables.
- **Sharpness and the multi-agent upgrade:** four exact-half witnesses and four strict-majority refutations (0, 15, 0, and 156 RUP additions). The ordered $n=3,k=5$ cap-four refutation takes 82,128 additions on sizes $\{1,3\}$, with SAT controls on $\{1,2,4\}$ and $\{2,3,4\}$.

- **Omega two-agent budgets:** the full and support-pruned $(7,3)$ tables each check 16,384 profiles and 4,194,304 DSIC comparisons, including identities. The restricted $(8,3)$ and $(9,4)$ witnesses check 8,464 and 16,641 profiles and 1,557,376 and 4,293,378 comparisons, respectively. Also checked: 56 deletions, two depth-two OR deviations and five independent-set leximin deviations.
- **Omega PO ladders:** seven LRAT proofs with 32, 1,906, 1,811, 1, 2, 1 and 37 RUP additions in manifest order; two window counterprofiles; two PO controls, each with 225 profiles and 6,750 DSIC comparisons.
- **Omega three agents:** 100,000 trials per candidate or control and seven exhaustive minima. In size-set order $\{1,2,3\},\{1,3\},\{1,3,5\},\{1,4\},\{1,5\},\{1,5,6\}$, the SAT witnesses check 68,921; 17,576; 32,768; 9,261; 1,728; and 2,197 profiles and 8,270,520; 1,318,200; 3,047,424; 555,660; 57,024; and 79,092 nonidentity deviations. The two refutations check 1,794 and 7,826 RUP additions.
- **Omega adaptive cuts and fiber caps:** 40 rational LP witnesses (1,229,424 nonidentity comparisons), seven four-row dual checks, and eight finite refutations. For the two equal and then six weighted cases in note order, the refutations use 112, 1,202, 1, 3, 8, 1, 8 and 30 profiles with 121, 15,386, 0, 1, 3, 0, 8 and 43 RUP additions, respectively. The base Condorcet block checks 64 profiles and 896 nonidentity deviations. Three weak-half refutations check 6, 75 and 12 exact deletions on 3, 13 and 3 profiles; the weighted half witness checks 16,384 profiles and 4,161,536 nonidentity deviations.

The Ultra, Omega, and final sprint replays use the Python 3.10+ standard library; no SAT solver is needed for replay. These results are mathematical proofs supported by standalone witness and certificate checks, not additional Lean theorems.

### Version 2.0 replay

Run from the repository root:

```sh
python3 -I -S -B scripts/verify_small_alpha.py
python3 -I -S -B scripts/verify_po_trapping.py
python3 -I -S -B scripts/verify_n3_final.py
python3 -I -S -B scripts/verify_upper_final.py
```

All four commands ran with exit status 0 and empty stderr. Runtime inputs were copied byte-for-byte.

- **Small budgets:** 127 restrictions, 78,124 projected profiles and 9,565,936 utility-preservation/DSIC comparisons. The cap-two LRAT has 1,036 variables, 3,138 input clauses, 265 additions and 1,355 hints. The size-five selector checks 4,494 words and 50,477 forbidden patterns. The continuum tests cover 100,800 trials.
- **PO trapping:** 10 whole-fiber LRAT proofs (1, 517, 704, 3,967, 5,054, 243,574, 1, 465, 1 and 656 additions in verifier order), four whole-fiber SAT controls, 14 divisible witnesses plus their seeds, and 15 exact adaptive LPs. The lift replay checks 14 zero-share profiles, 102,000 interval profiles and 204,000 deviations, plus the exact slab-PO and uniform-utility-trap gaps.
- **Three agents:** the ordered four-label control uses 139 RUP additions; the four anonymous six-label proofs use 123,197, 58,168, 33,149 and 31,455. Seven interval SAT tables and three finer grids are checked; the finer grids cover 936,396, 4,915,680 and 19,471,920 comparisons. In the 125,000 exact trials, the reflected rule has 0 profitable deviations among 100,000 single-interval trials and 37 among 25,000 union trials.
- **Upper frontier:** each seven-label witness checks 16,384 profiles and 4,161,536 nonidentity deviations. The upper proof and two weighted refutations check 155, 300 and 24,352 additions. The 105 rational LP witnesses cover 33,865 profiles and 1,798,940 deviations.

| Input | SHA-256 (file bytes) |
| --- | --- |
| [cap-two-4.lrat.gz](scripts/final_small_alpha/cap-two-4.lrat.gz) | `699a61d1ab1e2411fd3eca9916f0bc2020569963ef3179d34eaa1e342a9fef23` |
| [word-template-5-3.json](scripts/final_small_alpha/word-template-5-3.json) | `ee8e6733b11feb89a62e891a375ba978cb819914569f12c03f2bf12b61fc2896` |
| [1111111_4.whole.lrat.gz](scripts/final_po_certs/1111111_4.whole.lrat.gz) | `80f4a0b9a63ef09e3b165179fdaf731cd79647e82e4b5b6e6d62919653c10f77` |
| [adaptive.json.gz](scripts/final_po_certs/adaptive.json.gz) | `f3e65cec3e2ccb950561cf04ab4e4f30d313696944bcd8e444a6f03b161d7772` |
| [a124.rup.gz](scripts/final_n3_evidence/a124.rup.gz) | `ef2b3d215c466cfb01f7632caa04460fe021d796a2c375d0c81d6e70b74412b5` |
| [a134.rup.gz](scripts/final_n3_evidence/a134.rup.gz) | `b38c1ea21b28bc8d82af07781eface695448a964a7494c4d4cc56159a7bd82ee` |
| [7-anonymous.json.gz](scripts/final_upper_certs/7-anonymous.json.gz) | `b180a0c068942c2586b338cbcea0e5d1e47fee2866dd5790acc1b4266b9af1f8` |
| [7-upper-rup.json.gz](scripts/final_upper_certs/7-upper-rup.json.gz) | `2daaa0a0765d5f6863429a066d70a49432a0a1301799527d009cf490b77ce0c2` |

Observed stdout SHA-256 digests:

| Verifier | SHA-256 |
| --- | --- |
| `verify_small_alpha.py` | `2d0c6447d5ddd342b5c9ba01f04d239a79e3d7396d6be2b8eca0575c2332e42e` |
| `verify_po_trapping.py` | `da0c0fe102ece6709db08950f61cf90c58f36ab63db5dcfbe5ad7f354568dcd8` |
| `verify_n3_final.py` | `8e935a4258859cac40cfe0274d0171804a63be861981d9d50224906bab7fb8f0` |
| `verify_upper_final.py` | `81817192386834a3b71235f845a0c631a05cbdc2989e0b16bfd916259777f714` |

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

## Citation, licensing, and disclosure

- **Code, Lean 4 formalizations, scripts, and certificates:** Licensed under the [MIT License](LICENSE) (© 2026 Yuanhongde Wang).
- **Preprint manuscript and compiled PDF (`paper/`):** © 2026 Yuanhongde Wang, licensed under [Creative Commons Attribution 4.0 International (CC BY 4.0)](paper/LICENSE) (`https://creativecommons.org/licenses/by/4.0/`). Any redistribution or adaptation of the manuscript must preserve attribution to the author (`Yuanhongde Wang`, ORCID `0009-0002-0915-1481`).

Cite Yuanhongde Wang (王袁宏德, ORCID `0009-0002-0915-1481`), *Non-Excludable Truthful Cake Sharing Beyond Position-Obliviousness: Polynomial-Time Realization, Strictness Boundaries, and Welfare Separation*, preprint (see [`CITATION.cff`](CITATION.cff) and [`.zenodo.json`](.zenodo.json)). Cite the archived Open Math Agents proof when referring to the original Lean construction.

AI tools assisted the research, implementation, and drafting. The baseline, T3 strict-incentive impossibilities, T4 universal egalitarian upper bound, and the position-oblivious impossibility without Pareto optimality (`position_oblivious_egalitarian_ratio_zero`) have Lean 4 kernel-checked proofs. The other results are presented as mathematical proofs, with exact finite checks and independently replayed refutation certificates for the stated test families.
