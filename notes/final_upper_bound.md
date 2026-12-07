# Lane 4 — normalized upper bound and weighted sharpness

| Model | Exact normalized optimum |
|---|---:|
| Seven equal fibers, keep **at most** six | **2/3**, anonymous and ordered |
| Weights (1,1,2,3,3), cost cap 8 of 10 | **0** — even a positive share is impossible |
| Weights (1,1,1,1,1,3), cost cap 6 of 8 | **1/3** — weak half is impossible |

The seven-fiber rule gives **γ(ε) ≥ 2/3 for 6/7 ≤ ε < 1** in the unrestricted cake problem under the weak budget. This work does **not** improve the continuum upper bound **γ(ε) ≤ ε**. Whether the unrestricted ratio exceeds 1/2 at 3/4 or 4/5 remains open.

## 1. Rigidity and adaptive inequalities

For a positive complementary profile L ⊔ R = I of lengths p and q, let Y = F(L,R). The guarantees give |Y ∩ L| ≥ γp and |Y ∩ R| ≥ γq. At γ = ε these sum to the cap, so **both bind and |Y| = ε**. This needs no DSIC. Full/full gives γ ≤ ε for any rule.

For positive proper sets C and D, put Y_S = F(S,I∖S), X = F(C,I∖D), E = C∖D, and G = D∖C. At X, agent 1 can report D to obtain Y_D; agent 2 can report I∖C to obtain Y_C. Adding their DSIC bounds gives
```text
|Y_D ∩ C| + |Y_C ∩ (I∖D)| ≤ |X| + |X ∩ E| − |X ∩ G|
                          ≤ ε + |E| − |X ∩ G|.
```
This is budget, two directed DSIC rows, and overlap capacity, with multiplier 1 on each. When C ⊂ D, the overlap row drops out. The two scores on the left are the complementary-root scores, less the two takes from G. The root guarantees therefore give
```text
|Y_C ∩ G| + |Y_D ∩ G| ≥ γ(1 + |G|) − ε.
```
At γ = ε, if the old output misses G, the new cut must take at least ε|G|.

For a separate Farkas test take balanced L,R and Z = F(I∖Y,Y). At F(L,Y), agent 2 can get all of Y by reporting R, and agent 1 can get Z by reporting I∖Y. Budget, both DSIC rows, and the capacity of L ∩ Y give |Z ∩ L| + |Y ∩ R| ≤ ε. Choose the raw corner placing as much of Z as possible on the left, separately in Y and I∖Y, subject to both proportional root guarantees. Adding nonnegativity outside L ∪ Y yields:

| ε | 1/3 | 1/2 | 2/3 | 3/4 | 4/5 |
|---|---:|---:|---:|---:|---:|
| Farkas right side with zero left side | −1/6 | −1/4 | −1/6 | −1/8 | −1/10 |

These duals exclude **geometries**, not the endpoint for an unrestricted rule. The 1/3 corner and the nested-cut inequality extend the earlier two-cut analysis.

## 2. Fixed cuts and adaptive split trees

Each LP enforces atom capacity, budget, both normalized guarantees, all directed unilateral comparisons on the listed ballots, and full-or-zero takes at the pinned roots. Fixed-cut tests prescribe atom lengths; adaptive tests leave them free and fix γ, since allowing both γ and atom lengths to vary gives bilinear constraints. All 105 endpoint witnesses have γ = ε. Full/full is included, so this proves the **exact optimum of the specified finite LP**.

Put L₁ = L ∩ Y, L₀ = L∖Y, and similarly on the right. Let H be a θ slice of each of the four pieces. Order the eight initial slabs as L₀∖H, L₀∩H, L₁∩H, L₁∖H, R₀∖H, R₀∩H, R₁∩H, R₁∖H; later cut bits refine within them. Define C = L₀ ∪ (L₁∩H), M = L₀ ∪ (L₁∖H) ∪ (R₁∩H), and root(S) = (S,I∖S). Every test first observes Y at root(L).

All rows cover ε ∈ {1/3, 1/2, 2/3, 3/4, 4/5}.

| Geometry | Calls after root(L) | Atoms | Ballots | θ |
|---|---|---:|---:|---|
| Fixed one cut | None | 8 | 37 | 1/2, 1/3, 1/4 |
| Fixed two cuts, small / medium | root(I∖Y) | 16 | 9 / 14 | small: all three; medium: 1/2 |
| Fixed three cuts, small / medium | root(I∖Y), then (L,R∖Y) | 32 | 12 / 17 | small: all three; medium: 1/2 |
| Adaptive two cuts | root(I∖Y) | 16 | 9 | 1/2, 1/3, 1/4 |
| Adaptive cross | root(C), then root(M) | 32 | 15 | 1/2, 1/3, 1/4 |
| Adaptive complement chain | root(I∖Y), then root(I∖Z) | 32 | 11 | 1/2, 1/3, 1/4 |
| Nested adaptive cross | root(C), then root(M △ (Z∖Y)) | 32 | 15 | 1/2 |

Small lists include L₁∩H and R₁∩H as interval reports, and later outputs and complements when defined. Medium fixed-cut lists also have three intervals crossing coarse atom boundaries. Fixed geometries take the other cut bits independently at density ε. The nested cross test varies the third partition with the **actual** child outcome Z: its symmetric difference with M is Z∖Y, so its chosen slices within Y are unchanged.

For one cut, a closed-form result covers **any finite refinement**. Offer the proportional fallback with take εwⱼ in atom j; use Y instead iff both voters weakly prefer Y. With the other ballot fixed, the voter either has no choice or truthfully gets a preferred option from the two-element menu. Both options spend ε, everyone gets at least their fallback score, and the root ballots are indifferent, so Y is pinned. This does not handle new reports splitting a realized fallback.

The tested midpoint systems at ε = 2/3 do **not** drop to 1/2, 5/9, or 4/7. The witnesses are not a rule on arbitrary interval reports. At 2/3, 3/4, and 4/5 the unrestricted bracket from these results and the existing half rule is still [1/2, ε]. No uniform strict gap is established.

## 3. Fiber certificates and lift

| Model | Lower certificate | Ordered upper certificate |
|---|---|---|
| Seven unit labels, cap 6 | Anonymous 2/3 and explicitly nonanonymous 3/5 tables, each checking 16,384 profiles and 4,161,536 nonidentity deviations | Ratio ≥ 5/7 refuted on 16,129 nonempty ordered profiles; **155** RUP additions |
| (1,1,2,3,3), cap 8 | Always choose the empty outcome | Ratio ≥ 1/10 refuted on 1,024 profiles; **300** RUP additions |
| (1,1,1,1,1,3), cap 6 | Ordered 1/3 table; 4,096 profiles and 516,096 nonidentity deviations | Ratio ≥ 3/8 refuted on 4,096 profiles; **24,352** RUP additions |

The next possible shares above 2/3 with denominator at most 7 and above 1/3 with denominator at most 8 are 5/7 and 3/8, respectively. Any positive share with denominator at most 10 is at least 1/10. The anonymous seven-label table uses counts 0 through 6 and is also an ordered witness attaining the ordered optimum.

The CNF gives each profile an eligible output. An output choice activates its line-menu flag, which propagates true-ballot utility thresholds; the row choice forbids its next higher threshold. A profitable deviation would force and forbid the same flag. The seven-label upper proof uses one label symmetry: within each membership class of the anchor profile (3,60), relabel so the chosen labels form an initial segment. This preserves the anchor, utilities, domain, and cap. Neither anonymity nor exact spending enters that refutation, and the weighted proofs use no symmetry. Including blank reports in the weighted refutations is harmless: any positive-domain table extends by mapping blanks to a fixed positive report, which blanks are indifferent to and positive types could already imitate.

**Cake lift.** Place slabs of widths wⱼ/W, where W = Σwⱼ, and apply the table at corresponding points parametrized by t in [0,1). Weak DSIC and normalized welfare integrate with the same weights. Finite interval reports give piecewise-constant ballot patterns in t and admissible outputs. Conversely, for measurable fiber-local rules, localizing true ballots and deviations and applying Lebesgue differentiation gives the finite constraints almost everywhere. A ratio above a finite optimum forces some output of cost at least c+1 almost everywhere. Approximate the pointwise maximizing profile by a piecewise-constant profile with vanishing anchors for nonempty reports; integration forces aggregate budget at least (c+1)/W. This upper transfer does **not** constrain rules coupling fibers.

**Other grids.** Four equal labels at cap 3 and six equal labels at cap 4 have direct strict-majority obstructions (disjoint ballots of sizes 2 and 2, or 2 and 4). A scan of primitive four-label integer weights with coordinates at most 10 at budgets 3/4 and 4/5 found no witness across 251 distinct signatures. This is exploratory, not an upper bound for arbitrary rational weights. Eight-label searches yielded no checked witness or refutation.

## Replay

[Promoted verifier](../scripts/verify_upper_final.py) · [Runtime evidence](../scripts/final_upper_certs/)

```sh
python3 -I -S -B scripts/verify_upper_final.py
```

The verifier and neighboring [certificates](../scripts/final_upper_certs/) need no SAT or LP package. Optional search sources use CaDiCaL compiled with `clang++ -O3`, Python-SAT for witness extraction, and SciPy/HiGHS for LP proposals. The native driver returned SAT (exit 10) on the anonymous 2/3 formula and UNSAT (exit 20) on the symmetry-reduced ordered 5/7 formula. All accepted proposals are replayed by exact arithmetic, with exact active-face reconstruction used when simple rational reconstruction fails. The RUP checker propagates on earlier clauses named by positive hints and requires the empty clause.
