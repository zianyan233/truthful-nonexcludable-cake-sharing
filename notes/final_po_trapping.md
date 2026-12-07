# Lane 2 — PO trapping below 2/3

**Open Problem 1b remains open.** Whole-fiber PO + weak DSIC + positivity is
UNSAT at the tested budgets 1/2, 3/5, and 4/7, among others, without any
prefix-ladder or exclusive-priority assumption. Those refutations do **not**
survive making the fibers divisible: all 14 divisible cases are SAT. All 15
one-anchor adaptive LPs are feasible at the sharp finite-model ratio γ = ε.
A two-profile adaptive trap rules out preserving the utilities of a particular
fractional continuum rule under a deterministic replacement of densities with
actual pieces of cake; it does not rule out other deterministic rules.

## 1. Exact PO and what the models encode

Use ordered nonempty reports as in the paper, with one outcome per profile.
Write C = A ∩ B, V = A ∪ B, and m for measure or weighted mass. A feasible
divisible outcome is PO if and only if it attains both bounds:

    m(Y ∩ V) = min(ε, m(V))
    m(Y ∩ C) = min(ε, m(C))

If approved mass is below its bound, add approved cake when there is slack
or exchange unapproved cake for approved cake. Once the approved bound is met,
if common mass is below its bound, exchange exclusively approved cake for
unselected common cake. Both operations weakly improve both agents and strictly
improve at least one. Conversely, attaining both bounds maximizes the sum of
utilities. The cuts are legal on finite interval unions modulo endpoints.

If the whole approved union fits, PO may permit unapproved mass in the slack.
The encodings set that mass to zero without loss: trimming each outcome to its
reported union preserves truthful utility, can only decrease the gains from
lies, and preserves PO.

**Whole fibers.** Enumerate all feasible whole outcomes. Keep exactly the
nondominated utility pairs, retaining all distinct masks that attain them.
Discard any option that misses an agent; on the finite domain, this is
equivalent to imposing some positive normalized ratio. Each ordered cell
chooses exactly one option. Against a fixed opponent, every chosen option
activates a menu entry. The entry forces the utility thresholds it attains for
each possible truth; the truthful option forbids thresholds above its own
utility. This encodes exactly weak DSIC in both roles, without symmetry or
ordering assumptions.

**Divisible fibers.** Before normalization, the integer widths are w and
the cap is c. Set W = sum(w). The search allows every amount in multiples
of 1/W². CaDiCaL imposes threshold monotonicity; an exact integer oracle checks
PO, positivity and every DSIC comparison, adding a clause forbidding the
particular coordinates responsible for each violation. The seed supplies
phase hints, not constraints. The independent verifier checks every returned
amount and comparison. This finite grid demonstrates rational feasibility;
by itself it would not justify UNSAT over real-valued amounts.

## 2. Track A: whole-fiber versus divisible results

“RUP” counts checked positive-hint LRAT additions, ending in the empty clause.
In the three one-step cases, the input CNF already has an empty option clause:
two distinct singleton ballots have combined fiber cost 1+1, 2+2, or 3+2,
respectively, greater than the cap. For the large seven-fiber proof we retain
the dependency cone of the empty-clause derivation, not a minimum
unsatisfiable core. The other nontrivial proofs retain the solver's
positive-hint proof with deletions.

| Widths | Cap | ε | Whole-fiber result | Divisible CDCL ratio |
|---|---:|---:|---|---:|
| 1,1,1 | 1 | 1/3 | UNSAT (1 RUP) | 1/6 |
| 1,1,1,1 | 2 | 1/2 | UNSAT (517 RUP) | 1/2 |
| 1,1,1,1,1 | 2 | 2/5 | UNSAT (704 RUP) | 2/5 |
| 1,1,1,1,1 | 3 | 3/5 | UNSAT (3,967 RUP) | 3/5 |
| 1,1,1,1,1,1 | 3 | 1/2 | UNSAT (5,054 RUP) | 1/2 |
| 1,1,1,1,1,1 | 4 | 2/3 | SAT (ratio 1/2) | 2/3 |
| 1,1,1,1,1,1,1 | 4 | 4/7 | UNSAT (243,574 RUP) | 4/7 |
| 2,2,1,1 | 3 | 1/2 | UNSAT (1 RUP) | 1/2 |
| 2,2,2,1,1 | 4 | 1/2 | UNSAT (465 RUP) | 1/2 |
| 3,2,2,1,1 | 4 | 4/9 | UNSAT (1 RUP) | 4/9 |
| 3,2,2,1,1 | 5 | 5/9 | UNSAT (656 RUP) | 5/9 |
| 1,1,1,1 | 3 | 3/4 | SAT (ratio 1/2) | 3/4 |
| 1,1,1,1,1 | 4 | 4/5 | SAT (ratio 1/2) | 4/5 |
| 1,1,1,1,1,1 | 5 | 5/6 | SAT (ratio 1/2) | 5/6 |

All divisible cases also have an explicit witness at the *optimal* finite
ratio ε, including the 1/3 case where CDCL returned a different table.
The full/full profile bounds γ by ε. For the lower bound, choose a fixed set S
comprising the first ε fraction of each atom. Scan common cake, then exclusive
cake inside S, then remaining exclusive cake, left to right in each tier.
Stop at budget or when the approved cake is exhausted. When atom widths
are wⱼ/W and ε = c/W, every tier length and every cutoff amount is an
integer multiple of 1/W².

At the same scan position, truth has admitted at least as much true cake
and no more false cake as a unilateral lie. At a true point, reporting it
cannot move it later in the scan; at a false point, omitting it cannot move it
earlier. If the lie stops first, compare true mass at its cutoff. If the lie
stops later, compare false mass there and subtract it from the budget (truth
either spends the budget or already includes the whole true ballot). This
proves weak DSIC on the entire interval domain. The scan attains both PO
bounds. For any atom-union ballot A, the part in S has length ε·m(A).
Adding common cake outside S can displace at most its own length, all of
which the agent values. If common fills the budget, both utilities are ε.

The [omega note](omega_po_ladder.md) derives the fixed-S observation
for any predetermined finite family of interval reports: refine at their
endpoints before defining S. Thus an unrestricted divisible refutation based
on a **fixed** finite partition cannot succeed at any positive budget. This
argument does not extend to reports selected after observing an outcome.

### Lift checks

The seed table extends to an interval rule with PO and weak DSIC, but **not
positive normalized ratio**: take B = S and A = [0,1] ∖ S, closed modulo
endpoints. The outcome is S, with utilities (0, ε). The verifier checks this
counterprofile for every seed. It also checks PO and both unilateral lies
on 102,000 off-grid rational profiles at six budgets below 2/3, using exact
Fraction endpoint sweeps. These controls are not a proof of universal
truthfulness. We did not construct a separate full-domain extension of the
different CDCL table at 1/3.

A second natural lift, scaling each local outcome by slab length and
returning those pieces without global refill, fails even PO. Give both agents
the first half of every fiber. Scaling the full/full outcome to that half
spends ε/2, while a PO outcome gives both agents min(ε, 1/2) > ε/2. This
rules out the slabwise lift, not all possible extensions.

## 3. Track B: adaptive comparisons and exact LPs

### Locking equality and a trap against uniform fractional utilities

Let Y = f(A,B), assume m(C) ≤ ε, and write x = m(Y ∩ (A ∖ B)). Choose
H ⊆ Y ∩ (B ∖ A) of length h. At A′ = A ∪ H the new common mass m(C)+h
is at most ε and PO selects it all. The first exclusive cell is unchanged;
let its new selected mass be x′. True A′ can report A and recover
m(C)+h+x, so x′ ≥ x. True A can report A′ and recover m(C)+x′, so x′ ≤ x.
**Hence x′ = x.** Up to trimming unapproved cake, A ∪ Y corresponds to
taking all of Y ∩ (B ∖ A). The equality is symmetric in the two roles and
uses actual outcome-dependent pieces.

For the minimal complement L = A ∖ B on a covering profile, assume that L
is nonempty. If X = f(L,B) and x₀ = m(X ∩ L), then the two DSIC comparisons
give x ≤ x₀ ≤ x + m(C) − m(X ∩ C). Removing selected cake, A ∖ Y, gives a
disjoint profile if all common cake was selected. The new type values the
old outcome at zero, so that DSIC direction gives no positive lower bound.
For disjoint incomplete A,B with unapproved U and m(A ∪ B) ≥ ε, the two
comparisons give:

    m(f(A ∪ U,B) ∩ A) ≤ x ≤ m(f(A ∪ U,B) ∩ (A ∪ U)).

By PO, the right inequality also says B's utility cannot rise at that
cover. Exchange roles for the other extension. Neither inequality forces
the newly approved part of U to be selected.

**A fractional continuum benchmark.** Allow pointwise densities in [0,1]
and interpolate uniformly between four densities: zero, the indicator of C,
that indicator plus ε on V ∖ C, and the indicator of V. Stop when mass
hits the budget. The same pointwise true/false comparisons prove DSIC, and
the two exact PO bounds still hold. When common cake is below budget and the
union exceeds it, the exclusive density is q = (ε−m(C))/m(V ∖ C). For an
exclusive demand of length a, the utility m(C)+qa is at least ε·(m(C)+a):
if q < ε, the difference is minimized at a = m(V ∖ C), where it is
ε·(1−m(V)) ≥ 0. The union-fits and common-fills cases also meet the bound.

**No deterministic weak-DSIC rule on actual subsets preserves all these
benchmark utilities.** Start from disjoint covering halves, where the
benchmark gives ε/2 to both. From the hypothetical deterministic outcome,
take H in the second half of length h = ε/4. Matching the benchmark
utilities implies PO (the utilities attain the maximal sum), so the locking
equality applies. The first exclusive mass remains ε/2. But the uniform
fractional benchmark at the new profile prescribes (ε−h)/(2(1−h)), strictly
less by h(1−ε)/(2(1−h)). This is an exact adaptive obstruction to that
particular utility prescription, not a theorem forcing γ = 0.

### One-observed-outcome LPs

Start from disjoint A,B with measures a,b. Refine the domain using the
observed outcome Y, taking the atoms:

    A ∩ Y, A ∖ Y, B ∩ Y, B ∖ Y, U.

Pin the base outcome to the first and third atoms. Admit **all** nonempty
unions of the resulting four or five cells, not just the listed deviations.
This includes every incomplete extension, minimal-complement report,
removal of selected cake, and addition of selected subpieces supported
by that refinement. Impose the box constraints, exact PO, all DSIC
inequalities and uᵢ ≥ γ·m(Aᵢ).

For each of 1/3, 2/5, 1/2, 3/5, and 5/8, check three branches for
(a,b,x), where x = m(A ∩ Y):

| Base geometry | Selected first-side mass x | Exact optimum |
|---|---:|---:|
| a = b = 3/8 | ε/2 | ε |
| a = b = 1/2 | ε/2 | ε |
| a = b = 3/8 | ε/2 − 1/24 | ε |

Every branch has an exact primal at γ = ε and an exact nonnegative dual
combination bounding γ by ε. Each dual has one nonzero multiplier. The
verifier checks every rational primal row and recomputes the dual
combination. Thus the tested one-anchor constraints cannot contradict
positivity at those splits. The certificates do not cover all anchor
geometries or splits, nor do they make solutions on different refinements
consistent with one interval rule. A next step is to require a **second**
observed outcome after a trap profile, refining again while pinning both
outputs, and ask whether repeated reshuffling forces the best ratio to zero.

## 4. Reproduce

[Promoted verifier](../scripts/verify_po_trapping.py) · [Runtime evidence](../scripts/final_po_certs/)

From the repository root, run:

    python3 -I -S -B scripts/verify_po_trapping.py

Verification uses only the standard library and no network. The [promoted certificates](../scripts/final_po_certs/)
contain gzip-encoded SAT tables, positive-hint LRAT and rational
LP primals/duals. The [original lane directory](../final_sprint/lane2_po_trapping/) retains the search sources. The following commands document how the source evidence was generated from that directory (they are not needed for replay). Build CaDiCaL 2.1.3 with clang++ -O3 and pass its executable to:

    python3 -B run_whole.py /path/to/cadical

The whole search uses --lrat --no-binary. To regenerate the divisible tables:

    clang++ -std=c++17 -O3 -I<CADICAL>/src divisible_cdcl.cpp <CADICAL>/build/libcadical.a -o divisible_cdcl
    python3 -B run_divisible.py ./divisible_cdcl

For the adaptive certificates, python3 -B adaptive_lp.py uses SciPy/HiGHS
only to propose primals and duals. Acceptance checks use exact rational
arithmetic and do not import those packages.
