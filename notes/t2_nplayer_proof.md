# T2 investigation: pairwise overlap for any number of agents

**Status.** This is a proof on a restricted overlap domain, and a disproof of the proposed extension on the unrestricted domain. It is **not** a proof or disproof of unrestricted T2. The restriction is on the truth, not on the deviation: a voter who shares no positive-length piece with two opponents simultaneously cannot gain by *any* report, even one that creates such pieces. In particular the result includes chains and cycles of pairwise overlaps with no triple overlap. Merely assuming an empty intersection of all n reports is not enough.

## Source and scope

I read the indicated working-tree file, `/Users/apple/.gemini/antigravity/scratch/open-math-agents/proofs/mo-386375.lean`. It ends in `sorry` and targets the originally conjectured nonexistence statement. The construction is present at the **same repository-relative path** in Git object `a1a4c8936f99bacf304c1a21e750f27998a2ef0a`, with the opposite conclusion, `OMA.disproof`. The definitions `mass`, `quota`, `shared`, and `gift` there are the starting point below. This investigation read that object without checking it out; it did not run a Lean kernel check. The result below is a mathematical proof, not a new Lean formalization.

The distinction from [Bei, Lu and Suksompong, *Truthful Cake Sharing*](https://arxiv.org/abs/2112.05632) is important: pointwise strict positivity is not a positive worst-case egalitarian ratio. No position-obliviousness or Pareto optimality is asserted here.

## The regulated exact-support rule

Let $|D|$ denote Lebesgue measure. Fix $n\ge2$, $\varepsilon>0$ and take, for example, $r=\min(1/16,\varepsilon/2^{n+2})$, $c=2r$. More generally any $0<r<1/8$ with $2^n c<\varepsilon$ suffices. Work modulo endpoints until the last step. Enumerate the dyadic points in $[0,1)$ without repetition as $a_0,a_1,\dots$ and use windows
$$W_j=[a_j,\min(1,a_j+r2^{-j-1})),\qquad P=\bigcup_j W_j.$$
Thus $|P|\le r$ and every positive-length interval has positive intersection with a window. Write $v(D)=\max_j |D\cap W_j|$. When the supremum is positive it is attained since the window lengths tend to zero; otherwise every index is a maximizer. Break ties by least index.

Canonicalize each report by merging its closed components and replacing each $[a,b]$ by $[a,b)$. For $S\subseteq[n]$ let $E_S$ be the set of points in $[0,1)$ whose exact set of reporters is $S$. For each voter $i$ define
$$B_i=\bigcup_{j\ne i} A_j,\qquad m_i=|(A_i\cap B_i)\setminus P|,\qquad q_i=(r-m_i)_+/2.$$

* If $|S|\ge2$, take the leftmost $\min(c,|E_S|)$ units of $E_S$.
* In $E_{\{i\}}$, take the leftmost $\min(q_i,v(E_{\{i\}}))$ units of its intersection with a maximizing window.
* Take nothing in $E_\varnothing$. Return the closure of the union of the selected half-open pieces. Zero-length slices are empty.

A leftmost slice is obtained by traversing the finitely many components from left to right, taking whole components and, if needed, an initial part of the next. **Only the scalar quotas use the infinite pool**; the outcome is not an infinite union. Every positive-length piece taken is a nondegenerate interval or a finite union of them.

**Anonymity, budget and positivity on the entire domain.** Relabeling voters just relabels their support cells and quotas; the geometric tie breaks and final closure are identical, not merely equal in measure. There are $2^n-1$ nonempty index sets, each contributing at most $c$, so the total length is strictly below $\varepsilon$. If $A_i$ has positive intersection with the other reports, some multilateral cell containing $i$ has positive length and contributes positively to $i$. Otherwise $q_i=r/2$ and its singleton cell contains an interval of positive length, so its best window yields a positive gift. Hence the closure really belongs to $\mathcal U$ and changes no utility.

## Restricted DSIC theorem

Fix *arbitrary* opponents and let $A$ be voter $i$'s true type. Assume
$$\left|A\cap\bigcup_{j<k,\ j,k\ne i}(A_j\cap A_k)\right|=0.\tag{H}$$
Then reporting $A$ maximizes true utility over all $X\in\mathcal U$. Opponents may have arbitrary multiplicities away from $A$. Neither $X$ nor the resulting profile is required to satisfy (H).

**Proof.** Partition the cake by the fixed opponents. Let $D_0$ be where none claims, and $D_j$ where exactly opponent $j$ claims. Put $C_j=A\cap D_j$, $H_j=X\cap D_j$, $V=v(A\cap D_0)$, and let $q_i,q_i'$ be the initial and changed quotas. Up to a null set these cells exhaust $A$, by (H). The truthful utility is exactly
$$u=\min(q_i,V)+\sum_{j\ne i}\min(c,|C_j|).\tag{1}$$
Write $Y$ for the changed raw outcome, $y_0=|Y\cap A\cap D_0|$ and $y_j=|Y\cap C_j|$. In $D_0$ only $i$ can cause selection, in a single window; thus $y_0\le\min(q_i',V)$ even if a false claim changes the chosen window.

The key bound is **per opponent column**, including room for the deviator's singleton gift:
$$y_j+q_i'\le c.\tag{2}$$
Indeed in $D_j$, the changed outcome uses at most $\min(c,|H_j|)$ from the pair and at most $q_j'$ from $j$'s singleton gift. Set $h=|H_j\setminus P|$. Both changed overlap masses are at least $h$, so $q_i'+q_j'\le(r-h)_+$. If $h\ge r$ both quotas vanish. If $h<r$, then $|H_j|\le h+r$, giving (2) by addition. Other opponents' changed quotas do not enter this column.

If some $|C_j|\ge c$, charge $y_0$ against **one** such column using (2), not against all of them. Each other column satisfies $y_k\le\min(c,|C_k|)$ by (2) and containment. Summing proves the claim by (1).

Otherwise truth took every $C_j$ in full. Put $K_j=(C_j\setminus P)\setminus X$ and $K=\sum_j |K_j|$. Hidden cake in $K_j$ now has just one reporter, $j$, so it is outside every possible changed gift there. Thus $y_j\le|C_j|-|K_j|$. Moreover $m_i\le m_i'+K$: every old shared outside-pool point still reported by $i$ remains shared, and (H) accounts for all remaining old points up to null sets. Phantom claims can only add to the new mass in this comparison. The positive-part formula gives $q_i'\le q_i+K/2$. Consequently
$$u'\le \min(q_i,V)+K/2+\sum_j |C_j|-K\le u.$$
Closure and the original closed-interval endpoint convention do not affect the inequality. This proves the theorem. In particular for $n=2$ (H) is vacuous. For any $n$ on the domain with no positive-measure triple overlaps **every** voter satisfies (H).

## Unrestricted DSIC: an exact disproof of this candidate

Take $A_1=A_2=A_3=[0,2c]$; put any additional voters in an interval disjoint from this one. Truth allocates length $c$ inside $A_1$. If voter 1 instead reports $[c,2c]$, the left half now has supporter set $\{2,3\}$ and the right half has supporter set $\{1,2,3\}$. Both cells get length $c$, and **both** count for voter 1. The true payoff doubles to $2c$. Changing the singleton-quota formula cannot repair this example: there are no singleton pieces in either half. What (2) fails to control is two *multilateral* grants in the same opponents' column.

## Group strategyproofness: even two agents can both gain strictly

Use “weak GSP” to forbid a deviation strictly improving every coalition member; “strong GSP” also forbids a weak improvement for everyone with at least one strict improvement. The regulated rule fails even weak GSP, **within the pairwise-overlap domain**.

Take two disjoint short closed intervals $I,J$ of total length at most $c$, each having positive measure outside $P$. Such intervals exist: the complement has positive measure, hence has distinct density points with arbitrarily small disjoint neighborhoods. Keep other voters in an interval separated from $I,J$ (choose the neighborhoods small enough). With truthful disjoint reports, each singleton receives only some of its cake inside $P$. Let both report $I\cup J$. The pair cell is now all of $I\cup J$ and is taken in full. Each agent gains strictly. There is no blocking, transfer or change of outsiders' reports. The same construction serves any prescribed coalition size $s\in[2,n]$: take $s$ disjoint sufficiently small neighborhoods of distinct density points and have all $s$ report their union. For $s>2$ the deviated profile need not respect the restricted domain; the two-voter example already disproves both group properties on it.

## What a finite grid can and cannot verify

On a *known* finite dyadic grid there is also a positive control with all four properties and strong GSP: put one fixed positive window inside every grid atom, with total length $<\varepsilon$, and select the part of their union claimed by anyone. At truth each voter already gets the measure of **all** its cake in the window pool, the largest possible payoff in the range. This proof is exact for grid-aligned types. It does **not** prove T2 on the full domain: a short report can fit in a gap. Replacing the finite grid by the dense pool restores positivity but no longer produces finite-union outcomes (e.g. when all report the whole cake).

### Exact tests

From this directory run `python3 -B fuzz_nplayer.py --per-n 100000 --seed 386375`. The full machine-readable results, first violating profiles, rational before/after utilities, generator counts and explicit manipulation checks are in `fuzz_results.jsonl`. The harness represents each of 256 coarse dyadic atoms by its window (length $1/32768$) and remainder. Reports are arbitrary nonempty unions of coarse atoms; output boundaries can cut atoms at window endpoints. Exact utilities are computed with Python `fractions.Fraction`. Here $r=1/128$, $c=1/64$, $\varepsilon=3/4$ satisfy the stated budget inequality for all three $n$. This finite window family has the positive-intersection property for the **tested algebra**, which is all the proof uses on these inputs. A changed output is scored on the original type, never the lie.

| $n$ | Deviations | Constant singleton quota: DSIC failures | Regulated: DSIC failures | Trials satisfying (H) for the deviator | Regulated failures on (H) | Fixed-grid control failures |
|---:|---:|---:|---:|---:|---:|---:|
| 3 | 100,000 | 19,011 | 14,859 | 72,148 | 0 | 0 |
| 4 | 100,000 | 18,211 | 15,501 | 63,701 | 0 | 0 |
| 5 | 100,000 | 18,054 | 16,022 | 55,288 | 0 | 0 |

The unregulated version uses the same cells and a constant singleton quota $r/2$. It failed even on (H): 3,994, 2,209 and 1,264 times respectively. Regulation removed every such observed failure, but **not** the unrestricted failures. For each version there were also 4,348 permutation checks per $n$; budget and positivity were checked on both profiles of every trial. Generators include pairwise overlaps with empty first-three intersection, scattered multi-interval supports, nested types, planted triples, dropping shared subsets, adding phantom exclusive claims, and simultaneous removals/additions. For each $n$, the scripted triple witness returned $1/64\to1/32$ and the two-person coalition witness returned $(1/32768,1/32768)\to(1/128,1/128)$.

An earlier 32-atom prototype and its separate `partial_trials.jsonl` are retained for reproducibility. That experiment used different calibration and also recorded budget failures at $n=5$; it is not counted in the table. The final harness uses the proven uniform budget bound and checks a fixed-grid control to distinguish genuine incentive failures from utility bookkeeping errors.

**Open step.** A full proof still needs a rule that preserves positivity while coupling the grants on *both* sides of a fixed opponents' cell when the opponents themselves have multiplicity at least two. The triple witness rules out independent caps on exact multilateral cells; it does not rule out all mechanisms.
