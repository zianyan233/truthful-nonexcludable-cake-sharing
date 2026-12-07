# 017-omega-n3-unrestricted

**Target A.** A single shared prefix that depends only on the multiplicity strata, supplemented only by singleton gifts, cannot ensure pointwise positivity. Any shared-prefix rule that only rescues agents it has not served also admits a two-interval withdrawal. A genuinely order-dependent serial alternative is positive and within budget but manipulable. All seven candidates fail weak DSIC in exact tests. This does not rule out unrestricted T2.

**Target B.** There are independently checked six-label tables at cap five for all four requested smaller size domains and two supplementary domains. Independently replayed refutations on `{1,4}` and `{1,3,5}` rule out **every rule that keeps five labels whenever the reported union is all six**, even without anonymity. They do **not** rule out all rules that can keep fewer. No lift solving Open Problem #3 is established.

Read-only starting points: [paper §5](../paper/main.tex), [restricted T2 proof](../notes/t2_nplayer_proof.md), [earlier unrestricted T2 experiments](../notes/t2_unrestricted/t2_final_report.md), and [Ultra Lane 3](../notes/ultra_tight_and_n3.md).

## A. One cap, pool charges, and sequential repair

Use half-open representatives up to endpoints and close the positive-length pieces of the final output. Let `M_j` denote approval by at least `j` agents; let `E_i` be the exclusively claimed set for voter `i`. Set `r = 1/16`, `c = 2r = 1/8`, and use the strict budget `ε = 3/4`. The explicit dense window pool `P` below has length `r`. For a finite interval set `D` and a quota `q`, a gift takes the leftmost `min(q, max_W |D ∩ W|)` units in the first maximizing window. The widths tend to zero, so a positive maximum is attained, and density gives a positive overlap for every positive-length interval. Every candidate takes at most a length-`c` prefix plus gifts inside `P`, so spending is at most `c+r = 3/16 < ε`. Each candidate has a nonempty finite-interval output: with positive shared mass its prefix is nonempty; otherwise at least one exclusive gift is positive.

Write `H=|M₂ ∖ P|`, `h_i=|A_i ∩ (M₂ ∖ P)|`, `T=|M₃ ∖ P|`. The default base is the leftmost length-`c` prefix of `M₂`, clipped at its length.

| Candidate | Gifts / modification to the shared prefix |
|---|---|
| Global debt | One gift from each `E_i`, quota `(4r−H)_+/6`. |
| Own debt | One gift from each `E_i`, quota `(r−h_i)_+/2`. |
| Interaction debt | One gift from each `E_i`, quota `(4r−H−h_i−T)_+/12`. |
| Triple first | Interaction debt, with `M₃` scanned before `M₂∖M₃` under the same single cap `c`. |
| Parallel rescue | Give one full best-window gift from the report of each voter missed by the shared prefix. |
| Serial rescue | Visit agents in fixed order; give the same gift only if the outcome so far misses the current voter. |
| Serial marginal | In fixed order, give from the report outside the shared prefix and outside the geographical blocks reserved by earlier winning windows. Reserve the **whole block** of the winner, not just its paid window. If no positive gift is available and the voter has not yet been served, fall back to a best window in their full report. |

All three rescue/marginal rules are pointwise positive: each missed agent gets a full best-window gift, with the fallback covering any reserved-block obstruction. For three agents, parallel and serial rescue coincide: if the shared prefix is nonempty it already serves at least two agents; if it is empty, all positive reports are pairwise disjoint in measure and no gift serves another agent. Serial marginal does not skip merely because an agent has a positive share, and does depend on order.

### Two mechanism-class obstructions

1. **Multiplicity-only shared selection plus singleton-only gifts cannot be positive.** Suppose the shared part depends only on `(M₂,M₃)` modulo null sets. For `M₂=I`, `M₃=∅` its selection `Y` must leave a nondegenerate interval `D` in a gap, by the strict budget and finite-interval output property. Use reports `(I, closure(I∖D), D)`, taking `D` strictly inside the gap. Multiplicity is two almost everywhere and there is no positive-length singleton cell. Thus the third voter gets zero. Changing any singleton quota cannot repair the failure. This applies to both fixed geometric priority orders tested here.
2. **Only-if-missed rescue fails independently of its ordering and quota.** Take disjoint intervals `J,D`, with `0<|J|≤c`. At truth `(J,J,J∪D)` the shared prefix takes all of `J`, and no agent is rescued. Agent 3 can report just `D`, leaving the same shared prefix, now supported by the first two agents. Positivity on the changed profile requires some positive selection inside `D`. The deviator keeps access to all `J` and gains this new selection on their original type. The same proof covers any shared stage that takes all of `J` on both profiles followed by a stage that takes nothing if everyone has been served.

### Exact tests and minimized withdrawals

This adapts the supplied fuzzer's bitmask/interval approach. Let the 24 atoms be equal intervals and place a distinguished rightmost window of width `w=1/768` in each atom. In the remaining `31w` of that atom, at stage `d=0,1,…` cut out a centered window from each of the `2^d` remaining intervals, each of width `w/2^(2d+1)`. These windows fit, their total length is `w`, and the remaining intervals shrink in diameter, making the windows dense. Order the distinguished windows first by atom, then all smaller windows by stage and position. Thus each coarse-aligned nonempty gift domain has best-window value exactly `w`; all quotas and utilities are integers in units of `1/9216`. Gifts sharing a distinguished window are nested initial slices, so they are counted by their union, not summed. The budget and positivity checks score both truthful and changed reports; weak DSIC scores both outcomes on the same original type. The fixed-grid control takes all claimed distinguished windows; it is not positive on arbitrary off-grid reports.

The run uses seed `170386375` and 100,000 trials per rule. Of these, 47,654 truthful profiles and 47,661 changed profiles have triple overlap, 56,196 lies are strict withdrawals, 29,039 of the withdrawals hide positive triple overlap, and 4,348 trials check a cyclic permutation.

| Candidate | DSIC violations | Positivity failures | Budget failures | Permutation failures |
|---|---:|---:|---:|---:|
| Global debt | 9,909 | 25,976 | 0 | 0 |
| Own debt | 1,188 | 27,069 | 0 | 0 |
| Interaction debt | 7,985 | 28,348 | 0 | 0 |
| Triple first | 7,903 | 15,517 | 0 | 0 |
| Parallel rescue | 7,826 | 0 | 0 | 0 |
| Serial rescue | 7,826 | 0 | 0 | 0 |
| Serial marginal | 1,722 | 0 | 0 | 117 |
| Fixed-grid control | 0 | 0 | 0 | 0 |

The next table gives exhaustive minima **on this grid**, in lexicographic order by number of used atoms including the lie, total memberships including the lie, ordered profile masks, voter index, then lie mask. Indices start at zero; the low bit denotes the leftmost used atom. The fixed pool geometry makes empty gaps irrelevant. All minima happen to be strict withdrawals, although the search also includes expansions and exchanges. A continuum-global minimality claim is not needed or made.

| Candidates | Used atoms | Truth masks | Voter → lie | True utility before → after |
|---|---:|---|---|---|
| Global debt, interaction debt, triple first | 4 | `(3,12,15)` | `1 → 4` | `1/24 → 33/768` |
| Own debt | 3 | `(1,3,7)` | `2 → 6` | `2/24 → 65/768` |
| Parallel and serial rescue | 2 | `(1,1,3)` | `2 → 2` | `1/24 → 33/768` |
| Serial marginal | 5 | `(7,24,15)` | `1 → 16` | `1/768 → 2/768` |

The first withdrawal makes the rightmost atom exclusive to the broad third report, diverting a gift there without sacrificing the deviator's retained prefix utility. In the own-debt example, the withdrawal drops the deviator's charge but does not change shared eligibility: the hidden triple atom is still a pair. In the serial-marginal example the base keeps atoms 0–2, voter 1 initially reserves atom 3, and voter 2 then has no unreserved residual. Voter 1 can report just atom 4, causing voter 2 to gift atom 3; voter 1 then enjoys both.

A general impossibility cannot follow from a fixed finite list of divisible interval types alone: each such family induces a finite endpoint partition, and a fixed positive window in every partition atom has total mass below any positive budget. Selecting the claimed parts of those windows hits every type in the family, and truth already attains the maximum possible true utility in that pool. The class obstructions above instead use the rule's structure or a type chosen from an output gap.

## B. Six labels, keep at most five

All searches use **ordered** profiles. The cap encoding never assumes that a chosen outcome has five labels. For each profile it requires at least one eligible mask: at most five labels and a hit on every reported nonempty ballot. For each unilateral line an outcome flag stands for membership in the line's menu. A chosen mask forces its flag. For each true ballot, the flags force all attainable positive utility levels, and a chosen mask of score `s` forbids level `s+1` for that true ballot. Every chosen mask therefore maximizes that ballot's utility against all chosen masks on its line. One may choose any one of the masks flagged per row: a separate at-most-one encoding is not required. Conversely, any DSIC table sets the flags to its actual menus and the levels to its actual utility thresholds. A symmetry-broken run uses only label permutations preserving the first ballot to fix its unanimous row's outcome to an initial segment within and outside that ballot. An optional nonwasteful reduction removes selected labels approved by nobody: this preserves truthful scores and can only decrease deviating scores.

| Allowed sizes | Cap ≤5, no constant-spending assumption | Evidence / narrower model |
|---|---|---|
| `{1,3}` | SAT | 17,576 ordered profiles; 1,318,200 changed-report comparisons; minimum local share 2/3. |
| `{1,2,3}` | SAT | 68,921 profiles; 8,270,520 comparisons; minimum share 1/2. A union-or-omit witness suffices. |
| `{1,5}` | SAT | 1,728 profiles; 57,024 comparisons; minimum share 1/5. Supplemental control. |
| `{1,5,6}` | SAT | 2,197 profiles; 79,092 comparisons; minimum share 1/5. Supplemental control with a full ballot. |
| `{1,4}` | SAT | 9,261 profiles; 555,660 comparisons; minimum share 1/4. The witness is anonymous. Union-or-omit is UNSAT. |
| `{1,3,5}` | SAT | 32,768 profiles; 3,047,424 comparisons; minimum share 1/5. The witness is anonymous. Union-or-omit is UNSAT. |
| `{1,2,3,4,5}` | No unrestricted verdict | Union-or-omit UNSAT by either certified restriction; an additional full union-or-omit solver run also returned UNSAT. |

The ordered, symmetry-broken general full-size CaDiCaL195 run started with **238,328 profiles, 12,172,914 variables, 81,211,670 clauses**, but was stopped without a verdict. The additional anonymous encoding on sizes `{1,2,3,4,5}` had 41,664 rows, and the anonymous encoding including empty and full ballots had 45,760 rows. Those runs and an anonymous run warm-started from the smaller SAT witnesses were also stopped without verdicts. The anonymous search yielded a `{1,4}` table, verified as an ordered table with no anonymity-dependent inference. Among its 4,710 full-union rows, 2,520 keep fewer than five (1,566 keep four, and 954 keep three). The anonymous `{1,3,5}` witness keeps fewer than five on 7,308 of its 14,706 full-union rows. A run without a verified result is not evidence for either SAT or UNSAT.

### What the refutations prove beyond the encoded subclass

**Normalization lemma.** Fix a finite ballot domain on `k` labels. If a hitting DSIC rule keeps exactly `k−1` labels whenever the union is all `k`, then there is a hitting DSIC rule that keeps the whole union when the union is proper and uses the original outcome otherwise.

At a proper-union truth, the new rule serves the entire true ballot, so no deviation improves. At a full-union truth, the original rule serves at least `|b|−1` of the true ballot `b`. Any lie making the union proper leaves an unreported label, which must belong to `b` because the opponents are unchanged. The lie gives at most `|b|−1`. Deviations between full-union profiles are unchanged. This proves the lemma without anonymity or a lower bound on spending at proper-union profiles.

For the normalized rule, only comparisons between full-union rows remain. A voter with ballot `b` scores `|b|−1` if the omitted label is in `b` and `|b|` otherwise. Each full-union row has a nonempty choice over omissions that are not anyone's singleton. A chosen omission forces its menu flag on each line. A row choosing an omission in its own ballot forbids every menu flag corresponding to an omission outside that ballot. This is exactly DSIC for these rows; the same any-one-eligible-choice argument gives both directions of the encoding.

CaDiCaL195 (python-sat 1.9.dev26) generated proofs; DRAT-trim extracted RUP-only LRAT dependencies. The Python verifier regenerates the CNF, checks each addition from initial or earlier checked clauses by applying unit propagation to the negated addition, and insists on a checked empty clause. The two bundled refutations have 7,826 and 1,794 RUP additions, respectively. Neither symmetry nor voter anonymity is imposed in these proof formulas.

Consequently any hitting DSIC table on the full six-label domain with cap five **must** keep at most four at some full-union profile on each refuted subdomain. In particular the constant-five case is impossible, including measurable position-dependent constant-five fiber tables: localizing deviations and normalized welfare to base intervals gives a local DSIC, hitting table almost everywhere, by the differentiation argument of the prior report. Singleton padding extends the constant-one-omission obstruction to `k=n+3`: fix `n−3` voters at distinct singleton labels outside a six-label test set; positivity forces those labels, and a count of `k−1` leaves exactly five test labels. A constant count smaller than `k−1` at `k=n+3` is already excluded by the five-label variable-cap result from Ultra Lane 3: restrict the three active voters to five labels, pad with the same `n−3` singleton voters, and project to the five test labels, where the cap is at most four. Thus a count constant across profiles at each fiber cannot yield a budget below one at `k=n+3`, even if the count is allowed to vary with position. The finite proof does not settle variable counts, rules that couple fibers, or any unrestricted positive normalized ratio. A SAT witness on a proper ballot-size domain cannot itself be lifted to unrestricted reports, which can use other sizes, including empty and full local ballots. A complete six-label DSIC hitting table would give a finite-interval lift by applying it at each base point `t∈[0,1/6)` to the labels `t+j/6`: the local ballots are piecewise constant for any finite-interval reports, the pointwise incentive inequalities integrate, and each nonempty ballot gets at least one sixth of its size. Its cap gives a weak budget of `5/6` (strict only at a larger budget). No such complete table was obtained.

## Replay

From the repository root run:

```sh
python3 -B scripts/verify_n3_omega.py
```

The [verifier](../scripts/verify_n3_omega.py) needs only the standard library and the [evidence bundle](../scripts/omega_n3_evidence.json.gz). It replays the 100,000 trials, redoes the minimum search, scores every unilateral change in each witness, and replays the two refutations before printing `PASS`. To regenerate a DIMACS instance for an independent solver, use e.g. `python3 -B scripts/verify_n3_omega.py --mode sym --sizes 12345 --cnf /path/to/scratch/full.cnf`; `--mode union` regenerates the narrower certified model; `--mode anon` gives the version with anonymous rows. Write solver scratch outputs outside the repository.
