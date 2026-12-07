# Lane 3 — six-label barrier and connected-interval mechanism

**Result.** On six labels with a variable cap of five, anonymous weak-DSIC hitting tables do not exist, already on either `{1,2,4}` or `{1,3,4}`. This upgrades the measurable fiber-local barrier **with agent anonymity** to `min(k,n+3)/k`. The restrictions to ordered profiles and to unrestricted continuum reports are separate questions. For **single-interval** reports, an explicit anonymous rule gives a positive normalized share at **every** positive strict budget, not just `5/6` or `9/10`. The latter rule is manipulable for a two-component true type. For more than three voters the same rank argument uses cap $n$ and $m>n/arepsilon$.

## A. Six labels; variable cap five

The finite model permits every retained count at most five, not only omit-one or union-or-omit. The boolean row records whether each label is selected. Hitting is a positive clause on each nonempty ballot; no six labels may all be selected. Restricting candidates to the reported union is lossless: deletion of unapproved labels leaves the truthful utility intact and only lowers the utility a deviator can attain. The distinguished unanimous row is put in prefix form by a single permutation of labels; it is not an equivariance assumption. Anonymous rows are sorted ballot triples; ordered rows do not identify voters.

For each fixed pair of opposing reports and subset `S` of two or more labels, a line flag is forced if some row contains all of `S`. For each true ballot containing `S`, that flag forces the truthful row to keep at least `|S|` approved labels. Level one is already enforced by hitting. Thus no lie can attain more utility. Conversely an eligible weak-DSIC table satisfies the clauses by setting the flags and thresholds to their actual values. The independently checked proofs regenerate this CNF and use only positive LRAT hints for reverse unit propagation; an addition needs an actual conflict after its negation and the final addition must be empty.

| Ballot sizes | Anonymous | Ordered |
|---|---|---|
| `{1,2,4}` | UNSAT, 8,436 rows, 123,197 checked RUP additions | 46,656 rows, bounded run inconclusive |
| `{1,3,4}` | UNSAT, 12,341 rows, 58,168 checked RUP additions | 68,921 rows, bounded run inconclusive |
| `{1,2,3,4}` | UNSAT, 30,856 rows, 33,149 checked RUP additions | Not inferred from anonymous UNSAT |
| `{1,2,3,4,5}` | UNSAT, 41,664 rows, 31,455 checked RUP additions | Not inferred from anonymous UNSAT |
| `{1,2,3,4,5,6}` | UNSAT by restriction; direct run inconclusive | Not inferred from anonymous UNSAT |

Two further ordered searches over proof-derived profile sets (35,640 rows from `{1,2,3,4}` and 35,106 from `{1,2,3,4,5}`) also timed out. Ordered feasibility remains open. Including the empty ballot cannot undo UNSAT on a subdomain. No unrestricted six-label SAT witness or unrestricted continuum lift follows.

### What carries to the continuum

The relevant proof is [`thm:fiber-barrier` in paper/main.tex](../paper/main.tex), specifically its localization and aggregate-budget paragraphs. Fix `n≥3`, `k≥n+3`. Put `n−3` fixed singleton voters on distinct labels outside a six-label test set. They must be hit; projection of a table with universal cap `n+2` gives a cap-five table on those six labels. The anonymous rule remains anonymous among the three varying voters. The projected utilities and unilateral comparisons are unchanged. Either refuted subdomain is enough: the maximizing profile need not range over all ballot sizes.

More explicitly, for each unilateral comparison, realize it on an arbitrary small base interval with unchanged reports outside; locality removes the outside part of the incentive inequality. Differentiation then yields the pointwise inequality almost everywhere. Under positive normalized ratio, the same localization gives local hitting. There are finitely many profiles and comparisons, so one conull set works simultaneously. For almost every fiber there must now be a tested padded profile spending at least `n+3` labels. Use the first maximizer in a fixed finite order, approximate its level sets in measure by finite unions of intervals, and realize the resulting profile by labeled translates. Outside a mismatch set of size `η` this spends at least `n+3`; the weak aggregate budget therefore gives `ε ≥ (n+3)(1/k−η)`, and let `η→0`. For smaller `k` the existing four-/five-label ordered refutations and singleton padding apply unchanged.

If the continuum output is always a finite union of intervals, the argument also works with **pointwise positivity** in place of a uniform ratio on the unrestricted finite-union input domain. Every tested local ballot is nonempty, so its constant-across-fibers profile is admissible. The outcome on that profile makes the local hit/miss set piecewise constant up to endpoints. A miss set of positive measure contains a base interval on which the voter is missed; restrict their true report to the translates of that interval in their ballot and leave others fixed. Locality preserves the miss there while the voter approves nothing elsewhere, violating pointwise positivity. This substitutes for the ratio step only; it does not prove hitting for arbitrary measurable outputs or for connected-only input reports.

## B. Connected intervals: arbitrary positive strict budget

Let `C` be a linearly ordered set of `m` atomic labels, and allow every contiguous interval and also the empty report. Scan labels in order. For each prefix compute the maximum size of a matching between its labels and approving voters; keep exactly the labels where this rank increases. This is deterministic and anonymous (only matching sizes are used) and keeps at most three labels for three voters. It hits and is weakly DSIC:

1. Fix the opponents and let `G` be their selected labels under the same scan. Write `r(S)` for their maximum matching rank on labels `S`. Their matchable sets form a transversal matroid by matching augmentation. In particular adding a label that does not raise rank stays rank-neutral when the set to which it is added grows (diminishing returns).
2. With the additional voter reporting `A`, the increase above the opponents' rank on prefix `S` is zero or one. It is one precisely if some `a∈A∩S` satisfies `r(S−{a})=r(S)`: a larger matching must give that voter such a label, and such a label can be matched without disturbing an opponents' maximum. The rank increase persists at later prefixes by diminishing returns. Hence **every** outcome consists of `G` plus at most one extra label, at the first prefix with increase one.
3. If the truth is a contiguous interval `A⊆G`, it is served in full. Otherwise the first label `a∈A−G` is rank-neutral to the opponents at its prefix, so truth adds an extra label no later than `a`. This cannot happen before the first label in `A`. By contiguity the extra label lies in `A`. Truth thus attains the maximum possible `|G∩A|+1`. Only the **true** ballot was assumed contiguous in step 3: the opponents and the deviation can be arbitrary subsets in steps 1–2. Empty ballots were included in the proof.

For the continuum, divide the cake into `m` slabs of length `1/m`. Sample one point per slab at common offset `t`, or reflect the offset in every other slab. For any connected report, approved labels on each fiber are contiguous since the points occur in spatial order, even with reflections. Apply the scan independently to these labels. The finite statements integrate: each local DSIC inequality compares the true ballot to the outcome induced by the lie, and each nonempty true local ballot keeps at least one of its at most `m` labels. Thus the continuum rule gives normalized share at least `1/m`, spends at most `3/m`, and is anonymous. A voter with a **single-interval true type** is protected even against **finite-union deviations and arbitrary opposing reports**; this stronger one-voter guarantee does not require the other two types to be intervals. The endpoint breakpoints are finite, so the result is a finite union of intervals up to a harmless closure at endpoints. Choose `m>3/ε` for a strict budget `ε`. For example, `m=4` spends at most `3/4<5/6`, and `m=6` at most `1/2`.

### Locality and limits

The reflected version is not fiber-local in the paper's **equal-offset** sense, not even for some other fixed finite equal-spaced grid. For `m=4`, take a point `x∈(1/4,1/2)` in the reflected slab; its paired first-slab sample is `x'=1/2−x`. Put two agents entirely in the last slab. The third agent covers a neighborhood of `x`; moving their left endpoint across `x'` changes whether the rank first increases in the first or second slab, and hence selection near `x`. For any grid size `K` choose `x` with `x'−x∉(1/K)Z` and use neighborhoods small enough that no `K`-fiber through the neighborhood of `x` intersects the changed region. The two profiles agree on those entire equal-offset fibers. The verifier also checks an explicit four-slab witness. **This remains separable over the reflected fibers**; it is not a solution on arbitrary finite-union reports.

A direct two-component counterexample, using whole slabs, is `A={0,2}, B={0,1}, C={3}` with zero-based labels. The scan returns `{0,1,3}`. If the first voter reports just `{2}`, it returns `{0,2,3}`, increasing their continuum utility from `1/4` to `1/2`. The same four labels can be used in any larger grid with the remaining slabs unclaimed, and both orientations give the same manipulation. Positivity itself survives arbitrary unions: if the opponents’ baseline misses all of the true ballot, the extra label appears at its first approved label. It is the higher utility guarantee against deviations that fails.

Another class obstruction already holds on single intervals. Any rule that preserves its unanimous full-cake output `Y` when one voter replaces their full report by a positively sized interval in a gap of `Y` fails weak DSIC if it is pointwise positive. Such a gap exists under a strict budget with finite-interval outputs. As a full-cake type, that voter keeps everything in `Y` and strictly profits from the additional cake required in the gap. In particular this rules out forming the outcome as the union of anonymous report-by-report contributions, regardless of their individual quotas.

### Computation

The four capped connected-interval SAT tests include the empty ballot: `(m,c)=(4,3),(5,4),(6,5),(7,6)`. Additional CDCL tables at `(5,3),(6,3),(7,3)` reach the minimum possible cap (three disjoint singletons). At `m=8,10,12`, tables were generated by the rank scan with cap three and checked exhaustively; no assumption about convergence is needed. Every unilateral comparison is scored on the same true ballot before and after. In an anonymous table it suffices to vary a designated position with an unordered pair of opponents; this covers all labeled comparisons, including rows with duplicate or empty ballots.

The exhaustive finer-grid checks cover 936,396 ($m=8$), 4,915,680 ($m=10$), 19,471,920 ($m=12$) distinct truth/lie comparisons.

The exact rational experiment also tests four coupled heuristics: fixed-order left prefix of each residual report (serial reserve); right-endpoint order taking right residual prefixes (endpoint scan); a capped shared prefix followed by per-report residual gifts (shared reserve); and a prefix/suffix choice keyed to the median of report midpoints (median cutter). The geometric operations on the fixed lattice are exact integers in units of `1/240`, utilities are `Fraction`, and deterministic subsamples cross-check both resulting outcomes using direct `Fraction` geometry. Positivity and strict budget are checked on both profiles. These experiments can falsify heuristics; the proof, not random testing, establishes the matching result.

Seed `220303` gives 100,000 connected-interval deviations and 25,000 finite-union deviations, including 42,651 withdrawals and 17,604 expansions. The direct rational geometry cross-check covers 2,435 candidate/profile-pair evaluations. Numbers of strictly profitable deviations:

| Candidate | Connected intervals | Finite unions |
|---|---:|---:|
| serial-reserve | 1,884 | 838 |
| endpoint-scan | 2,308 | 1,495 |
| shared-reserve | 10,488 | 4,685 |
| median-cutter | 15,208 | 3,765 |
| reflected-greedy | 0 | 37 |

There were no positivity or budget failures for any candidate on either side of a tested deviation. The complete replay ledger includes concrete counterexamples and finite-grid counts.

## Replay

[Promoted verifier](../scripts/verify_n3_final.py) · [Runtime evidence](../scripts/final_n3_evidence/)

```sh
python3 -I -S -B scripts/verify_n3_final.py
```

The verifier needs only Python's standard library and the files in [final_n3_evidence/](../scripts/final_n3_evidence/). It independently regenerates formulas, replays the RUP additions, and checks every SAT table and the seeded continuum experiments. Search used [CaDiCaL 2.1.3](https://github.com/arminbiere/cadical/tree/rel-2.1.3) built with `clang++ -O3` via [build_solver.sh](../final_sprint/lane3_n3/build_solver.sh); [run_case.sh](../final_sprint/lane3_n3/run_case.sh) records the search invocation and [trim_lrat.py](../final_sprint/lane3_n3/trim_lrat.py) extracts only positive-hint ancestors of the empty clause. The solver and trim tool are not trusted by the verifier. See [search status](../final_sprint/lane3_n3/evidence/search_status.tsv) for the direct search outcomes and [standalone replay](../final_sprint/lane3_n3/evidence/replay.txt) for the certificate checks. No reference file or git history was changed.
