# 013-ultra-tight-and-n3 — research report

**A.** The unrestricted normalized upper bound remains **`α`** in this sprint. The enlargement chain is exactly feasible, and the one-observed-outcome atom model admits `γ = α` even with every pair of reports on those atoms present. At `α = 2/3`, the unrestricted optimum under a weak budget is still only bracketed by **`[1/2, 2/3]`** here. However, **`1/2` is sharp** for each tested fiber cap `(k,m) = (4,3), (5,4), (6,4), (6,5)`.

**B.** Unrestricted `n = 3, k = 5, keep ≤ 4` is **UNSAT**, already on ballot sizes **`{1,3}`**. The standalone watched-literal checker independently verified **82,128** RUP additions through the empty clause. Exact SAT witnesses on sizes `{1,2,4}` and `{2,3,4}` show that `{1,3}` is the **unique inclusion-minimal infeasible set of sizes** among `{1,2,3,4}`. For every `n ≥ 3`, every measurable fiber-local rule with a positive normalized ratio needs **`α ≥ min(k,n+2)/k`**, even with merely an aggregate budget.

## A. Two agents

### A1. Exact enlargement inequality

Use the weak budget `|Y| ≤ α`. Write `γ` for a guaranteed share `|Y ∩ A| / |A|` on each nonempty true report, i.e., the normalized measure of [Bei–Lu–Suksompong](https://link.springer.com/article/10.1007/s00355-023-01503-0), not the raw egalitarian approximation in [the repository's Theorem T4](../paper/main.tex). Full/full gives `γ ≤ α`. The same is an upper bound under a strict budget; in that case each individual rule satisfies `γ ≤ |M(I,I)| < α`, but this alone gives no bound uniformly separated from `α`.

Take complementary intervals `L,R` of lengths `p,q=1−p`, and let `Y=M(L,R)`, `x=|Y∩L|`, `z=|Y∩R|`. Then `x≥γp`, `z≥γq`, `x+z≤α`. Enlarge the first report to `L'=L∪Y`, of length `p+z`. Write `a,b,c` for the masses of the new outcome `Z` in `L`, `Y∩R`, and `R\Y`. Welfare and both directions of DSIC on this line require
```text
a+b ≥ s := max(x+z, γ(p+z)),       b+c ≥ t := γq,        a ≤ x.
0 ≤ a ≤ p, 0 ≤ b ≤ z, 0 ≤ c ≤ q−z,    a+b+c ≤ α.
```
Before the reverse DSIC cap `a≤x`, the minimum required spending is `max(s,t,s+t−z)`: the two required utilities overlap by at most `z`, and taking `min(z,max(s,t))` from the overlap and making up the remaining deficits in the exclusives attains the bound (each demand is within its corresponding report size). In fact `s=x+z`, because `γ(p+z)≤x+z`, and `t≤z`. Thus the exact inequality is just `α≥x+z`, **even with reverse DSIC**, as `(a,b,c)=(x,z,0)` is feasible. Enlarging to `I` also permits `Z=Y`: the full report's normalized utility is `x+z≥γ`. Symmetric enlargements and a rectangle of the two agents' enlargements by subsets of the same `Y` also permit reusing `Y`; adding selected points increases rather than decreases the approval share. No spending, anonymity, Pareto, or position assumption is needed for these conclusions.

### A2. Atom LP: all 2-, 3-, and 4-profile restrictions of the tested system

At saturation `γ=α` on `(L,R)`, the output spends `α` with `x=αp,z=αq`. Partition by `L,R` and the single observed outcome `Y`; the four weights are
```text
w = (αp, (1−α)p, αq, (1−α)q),   y = (w₁, 0, w₃, 0).
```
Each report is any nonempty union of the four atoms. The LP gives each ordered profile its own mass vector `v_P` within the atom capacities. It bounds `Σ_j v_{P,j}≤α`, requires `u_A(v_P)≥γ|A|` on truthful ballots, adds **both** directional DSIC inequalities on every unilateral edge using the true ballot for scoring, and pins the root to `y`. This permits an outcome to take arbitrary fractions within atoms. It does not restrict the mechanism to keeping whole atoms. The full/full alternative root uses the same four weights (an allowed refinement of the observed selected/unselected split); its two types are indifferent between outcomes of measure `α`.

The Python/HiGHS grid maximized `γ` for the entire `15 × 15` ordered-profile system, for `p ∈ {1/4,1/2,3/4}` and `α ∈ {1/4,1/2,2/3,3/4,9/10}`, with each root. **All 30 LPs returned `γ=α` to numerical precision.** The simultaneous witness in each 225-profile system applies to every rooted 2-, 3-, and 4-profile chain, branch, or cycle drawn from that system; solving those restrictions individually is unnecessary.

There is also an exact certificate, checked in the stdlib verifier. Let `f_j=αw_j`, so every report gets exactly its proportional share from `f`. Choose `y` if both reported types weakly prefer it to `f`; otherwise choose `f`. Holding an opponent fixed, either only `f` can result or the truthful report obtains its preferred alternative (ties do not affect DSIC). Both alternatives spend `α`; the rule pins the required root and gives all types at least `α`. This proof extends to any finite atom refinement of the observed `Y` and any `0<α<1`, not just the grid. On finite interval atoms the two mass vectors can be realized as actual allocations by fixed cuts within atoms.

**Scope.** The finite witness does not give a single mechanism on arbitrary measurable or finite-union reports: reports chosen after a *later* output may split the cuts used to realize `f`. The LP does not solve that adaptive refinement problem. All that is established for the unrestricted class is the trivial weak upper bound, why the enlargement fails, and why even dense one-root profile families of this form cannot tighten it. Neither a budget-dependent strict gap nor unrestricted tightness at `2/3` is established. A search for a stronger chain needs to retain information about a second observed output's actual selected subsets, not just increase the number of reports on one atom partition.

### A3. Sharp fiber-local results at the requested caps

For finite ballots, require every nonempty ballot `B` to get strictly more than half, encoded exactly as `2|S∩B|>|B|`. This is equivalent to a ratio greater than half on a **finite** table. Use all ballots (including empty), ordered voter positions, and a variable output count bounded above by `m`.

| `(k,m)` | Strict majority outcome | Certificate | Ratio `1/2` at cap |
|---|---|---|---|
| (4,3) | UNSAT | An initial empty row: two disjoint pairs each need both labels | Yes |
| (5,4) | UNSAT | 15 checked RUP additions | Yes |
| (6,4) | UNSAT | An initial empty row: disjoint ballots of sizes 2 and 4 need 2+3 labels | Yes |
| (6,5) | UNSAT | 156 checked RUP additions | Yes |

The lower witnesses use the repository's [three-label Condorcet omission rule](../paper/main.tex), independently reverified exact at `1/2`. For `m=k−1`, use it on three labels and always keep the rest. For `(6,4)`, partition the six labels into two triples and use it independently on each. Scores and cap add across blocks, so DSIC and the guarantee lift; indeed the verifier scores every unilateral deviation in each full table and finds exact ratio `1/2`. Pointwise DSIC and welfare integrate; a minimizing nonempty ballot can be localized to a base interval, anchoring an otherwise-empty opponent elsewhere. For strict budgets, these fixed-count witnesses require `α>m/k`; the stated endpoint at `α=2/3` uses the weak budget.

The measurable reduction below applies also to a uniform ratio `γ>1/2`: the local inequalities imply strict majority a.e. For `k=4,5,6` the refutations with `m=k−1` force some full-size outcome in almost every local table; the measurable maximizing-profile argument then forces aggregate budget `α≥1`. Thus varying the count and table with position at a budget below one does not beat half for these fiber widths either.

## B. Five labels, variable count, three agents

### B1. What the certificates prove

| `n,k,m` with cap `≤m` | Allowed ballot sizes | Result |
|---|---|---|
| 3,4,3 | {1,2,3} | UNSAT: 4 RUP additions (four-label control) |
| 3,5,4 | {1,3} | UNSAT: 82,128 RUP additions |
| 3,5,4 | {1,2,4} | SAT: 8,000 profiles and 456,000 deviations checked |
| 3,5,4 | {2,3,4} | SAT: 15,625 profiles and 1,125,000 deviations checked |
| 3,5,4 | {1,2,3,4} | UNSAT by restriction to {1,3} |

These classify all subsets of the four sizes: a set containing both 1 and 3 restricts to the refuted domain; otherwise it is contained in one of the two witnessed domains and inherits its table. Minimality here is among *sets of ballot sizes*, not among individual ballot masks or profile sets. The main four-size claim uses the checked restriction proof, not a raw verdict from the much larger CNF. Any full-domain table (including the empty and full ballot) would likewise restrict. The SAT tables certify only their own restricted domains.

The verifier regenerates the CNF with no symmetry-breaking or anonymity: each ordered profile has a one-hot variable row over all eligible masks, allowing every cardinality up to the cap. Eligibility means hitting each nonempty ballot (or meeting strict majority in A). On a unilateral line, an outcome flag is required by any profile choice on that line. For each true ballot `B`, a flag for utility threshold `j` means that utility at least `j` is available. An outcome flag implies its threshold for each positive score; threshold flags propagate downwards. Choosing a score `s` forbids threshold `s+1` for the true ballot. Thus any profitable deviation would both require and forbid that threshold. Conversely, for a DSIC table, set outcome flags to its menu and thresholds to the scores attained or exceeded somewhere in that menu. This realizes the CNF. It is a variable-count variant of the menu encoding in [the barrier note](../notes/bls_n_agents_barrier.md) and [the existing search script](../scripts/search_n_fiber.py).

Proofs were generated with local `python-sat` 1.9.dev26, using CaDiCaL 1.9.5 and [DRAT-trim](https://github.com/marijnheule/drat-trim) to extract RUP-only LRAT dependencies. Replay is independent of both tools. The Python checker accepts a learned clause only when negating it and applying two-watched-literal propagation to the hinted **already known** clauses reaches conflict. Positive hints only select which clauses to watch; the verifier calculates propagation itself. Tautological additions, unknown/negative hints, and missing empty clauses are rejected. Deletion lines were removed from the distributed proof; retaining already established clauses does not compromise RUP soundness. The witness checker instead uses direct cap, utility, and exhaustive true-ballot deviation tests.

### B2. Singleton padding and Lebesgue differentiation

Fix `n≥3` and let `m₀=min(k,n+2)`. Every DSIC, hitting finite table has at least one profile keeping `m₀` or more labels:

* **`k≤n`:** Give `k` voters distinct singleton ballots covering the labels; remaining voters can report any ballots. Hitting forces all `k`.
* **`k=n+1`:** If the table were capped by `m₀−1=n`, fix `n−3` distinct singleton voters outside a four-label test set. The other three report only on those four labels. Padding consumes `n−3` kept labels, so projecting onto the test set gives a hitting and DSIC table capped by 3, contradicting the four-label certificate.
* **`k≥n+2`:** If capped by `m₀−1=n+1`, choose five test labels and `n−3` disjoint padding labels. The three active agents use only the five test labels. The forced padding consumes `n−3` slots, leaving at most 4 in the projection even if the rule also spends on unused labels. Each active voter's utility and each unilateral difference are unchanged by projection. This contradicts the new five-label certificate.

Now let the cake rule act independently on each fiber indexed by `t∈T=[0,1/k)`, with label `j` representing point `t+j/k`. For each finite ballot profile `p`, write `F_t(p)` for its measurable kept set. Suppose the cake rule is DSIC and guarantees `γ>0`.

1. **Local DSIC.** For each fixed `p,q` differing at voter `i` and each interior interval `J⊂T`, realize `p` on `J`, and deviate to `q` only on `J`. Identical outside anchors keep all cake reports admissible and cause no utility difference off `J`. Cake DSIC gives nonnegative integral over `J` of `|F_t(p)∩p_i|−|F_t(q)∩p_i|`. Differentiation gives that inequality pointwise a.e.
2. **Local hitting.** For any `p_i≠∅`, let the focal agent approve only its `p_i`-translates of `J`; give outside anchors only to other voters where needed. The normalized guarantee gives nonnegative integral of `|F_t(p)∩p_i|−γ|p_i|` on every such `J`. Differentiation gives a.e. utility at least `γ|p_i|>0`. As the profiles and deviations are finite in number, there is one conull set on which the entire table is DSIC and hitting.
3. **One admissible profile approximates the pointwise maximum.** On that set, choose a profile maximizing `|F_t(p)|` using a fixed finite order for ties. This profile-valued map is measurable and the selected count is at least `m₀`. Approximate each of its finitely many level sets in measure by finite unions of intervals, resolving overlaps and gaps in the same fixed order. Give all voters a full-ballot anchor on an additional arbitrarily short base interval to assure nonempty reports. For any `ε>0`, the combined mismatch, anchor, and boundary losses can be kept below `ε`. The translated pieces are finite unions of intervals up to null endpoints; closing them does not affect the measures. On the matched part the budget spent is at least `m₀(1/k−ε)`. The aggregate budget holds on each such profile, so `ε↓0` yields **`α≥min(k,n+2)/k`**.

In particular, for `k≤n+2` this requires `α≥1`. No constancy in `t`, per-fiber spending cap, position obliviousness, anonymity, Pareto optimality, or reports of zero total measure are assumed. The proof does not constrain rules that couple different fibers.

## Replay

Run the [verifier](../scripts/verify_tight_and_n3.py) from the repository root:
```sh
python3 -B scripts/verify_tight_and_n3.py
```
Keep [`tight_n3_proofs.json.gz`](../scripts/tight_n3_proofs.json.gz) and [`tight_n3_witnesses.json.gz`](../scripts/tight_n3_witnesses.json.gz) alongside it. It prints `PASS` and exits 0 after all checks. The rational primal witnesses for the optional floating-point search replay without SciPy in the main verifier. No installed dependency is needed for certificate replay.
