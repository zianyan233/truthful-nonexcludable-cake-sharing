# Ultra Sprint 012 — Two-agent deterministic cake sharing below one half

**Yes.** There is a deterministic, anonymous, non-excludable, weakly DSIC
mechanism with budget **$3/7<1/2$** and exact normalized egalitarian ratio
**$1/6$**. It is defined by the frozen seven-label table
[`witness-7-3-anonymous.json`](../scripts/witness-7-3-anonymous.json). The same rule works
at any larger allowed budget. Its exact continuum approximation ratio to the
optimal **raw** egalitarian welfare is also **$1/6$**. This disproves a
universal $1/2$ positivity barrier; it does not determine the threshold
below $3/7$ or show $1/6$ is optimal.

The report and output domain is the one in the repository paper: nonempty
finite unions of closed nondegenerate intervals. No position-obliviousness
or Pareto optimality is imposed. The result does not contradict
[Bei–Lu–Suksompong, *Truthful Cake Sharing*, Theorem 6.2](https://arxiv.org/html/2112.05632#S6.Thmtheorem2),
which assumes both properties.

## 1. The finite witness

Number labels $0,\ldots,6$. A set is encoded by the sum of the powers of
two for its labels. For approval masks $a,b\in\{0,\ldots,127\}$, keep the
mask at `table[128*a + b]`. Empty masks are included for both truth and
deviations: an agent may be absent from one fiber of a legal nonempty report.
There is no optimization or solver call at play time. All 35 three-label
masks occur in the table. Consequently reweighting the same table cannot
lower its worst-case cost below $3/7$: the sum of the three largest widths
is at least $3/7$, and the table emits that triple somewhere.

The standard-library verifier checked:

| Property | Observed result |
|---|---:|
| Ordered profiles | 16,384 |
| Each output has at most three labels | Pass; maximum 3 |
| Exact set anonymity | Pass |
| Positive utilities for every nonempty ballot at every profile | 32,512 checks |
| Weak DSIC including empty ballots and deviations, both agents | 4,194,304 inequalities |
| Minimum positive-ballot normalized utility | $1/6$ |
| Minimum raw egalitarian welfare on full-parameter constant profiles, both ballots nonempty | $1/7$ |
| Minimum approximation to the divisible raw optimum on those constant profiles, at budget $3/7$ | $1/2$ |

The last two entries are restricted to constant profiles; neither is claimed
as a continuum guarantee. The verifier computes the raw benchmark exactly:
write $c,a',b'$ for common and the two exclusive approval measures, and let
$d=\min(\alpha,c)$. The common part can be taken up to $d$ first (one unit
of budget helps both by the same amount). The remaining allocations can
equalize exclusive takes up to their capacities, so the optimum is
$E^*_\alpha=d+\min((\alpha-d)/2,a',b')$. Equivalently, any allocation with
common take $z\le d$ has minimum utility at most
$z+\min((\alpha-z)/2,a',b')$, nondecreasing in $z$; the bound at $d$ is
attainable.

## 2. Continuum rule and exact ratios

For $t\in[0,1/7)$, use the fiber $\{t+j/7:0\le j<7\}$. A report $W_i$
induces $a_i(t)=\{j:t+j/7\in W_i\}$. Set $s(t)=F(a_1(t),a_2(t))$.
For every $j\in s(t)$, keep $t+j/7$.

More explicitly, split the parameter at $0,1/7$ and at every translated
report endpoint in $[0,1/7]$. On each open piece the two ballots are
constant. Include the translates of that piece for the kept labels, discard
zero-length pieces, take the closure, and merge touching intervals. The
endpoint convention changes no measure. Positivity below ensures that the
output is nonempty on the stipulated domain.

- **Budget.** $|A|=\int_0^{1/7}|s(t)|\,dt\le3/7$, with equality when
  both reports are the whole cake.
- **Weak DSIC.** Fix a true type, the opponent's report and a unilateral
  deviation. Away from the endpoints of all three reports, use the true
  ballot to measure utility in *both* outcomes. The corresponding finite
  DSIC comparison holds on each fiber. Integrating yields continuum DSIC;
  neither the partition nor its endpoints have to be invariant to reports.
- **Normalized fairness.**
  $$
  |A\cap W_i|=\int_0^{1/7}|s(t)\cap a_i(t)|\,dt
  \ \ge\ \frac16\int_0^{1/7}|a_i(t)|\,dt
  =\frac16|W_i|.
  $$
- **Raw approximation.** The minimum true utility is at least
  $\min_i |W_i|/6\ge E^*_\alpha/6$. Here $E^*_\alpha>0$ since each
  report contains a positive-length piece and the budget can serve
  a short piece of each.

**One explicit profile is tight for both ratios.** Let $h=1/168$.
On $0<t<h$, use masks $(1,126)$: agent 1 approves label 0 and agent 2
approves labels 1 through 6. The output is mask 65, keeping labels 0 and 6.
On $h<t<1/7$, use masks $(1,0)$; the output is mask 1. Close and merge the
translated report pieces as above. Agent 1 is served fully on her interval
of length $1/7$. Agent 2 receives $h$ out of $6h$. The raw optimum
is $6h$: serve all of agent 2's approvals and $6h$ from agent 1's
disjoint interval, at total cost $12h=1/14\le3/7$.
Thus both ratios are exactly $1/6$, even if the allowed budget is raised
and the rule unchanged. Minimum *absolute* raw welfare over continuum
profiles has infimum zero: take $h$ arbitrarily small.

**Which assumptions the witness drops.** For any $h>0$ with
$7h<3/7$, let both reports approve all seven labels on the same parameter
slice of length $h$, and nowhere else. The mechanism covers $3h$ of each
report; covering $7h$ is feasible, so the rule is not PO. For position
obliviousness, use full-parameter constant profiles $(3,5)$ and $(3,6)$.
Their two exclusive and common counts are all one, but their utility vectors
are respectively $(1,2)/7$ and $(2,1)/7$.

## 3. Symmetry-reduced and unrestricted finite runs

At the cell $a=b=[k]$, both ballots are fixed by cyclic shift. An
equivariant outcome at that cell must be invariant under a transitive
permutation. It is either empty (violates hitting) or the whole set (violates
cap $m<k$). This obstruction uses no incentive constraints, and applies
with or without anonymity. A dihedral-equivariant table is also
cyclic-equivariant. In particular **no** orbit compression under these
symmetries can find a positive witness, even at larger caps $m<k$.

We tested this using the exact one-cell projection: each inclusion bit
equals its cyclic successor, at least one bit is true, and at least one
bit is false. The projected CNF suffices to refute each full instance;
it does not impose any condition on non-equivariant rules. Glucose 4
returned recheckable RUP proofs for all 16 combinations below.

| Case | Cyclic only | Anonymous + cyclic | Dihedral only | Anonymous + dihedral |
|---|---|---|---|---|
| $(7,3)$ | UNSAT | UNSAT | UNSAT | UNSAT |
| $(9,4)$ | UNSAT | UNSAT | UNSAT | UNSAT |
| $(8,3)$ | UNSAT | UNSAT | UNSAT | UNSAT |
| $(11,5)$ | UNSAT | UNSAT | UNSAT | UNSAT |

The other searches did **not** impose label equivariance:

| Case | Mode | Observed result |
|---|---|---|
| Equal $(7,3)$ | Anonymous | **SAT**, CaDiCaL 1.9.5; 9,305 conflicts |
| Equal $(7,3)$ | Ordered | **SAT by the same verified table**; both ordered DSIC families explicitly verified |
| Weights $(2,2,2,2,2,2,1)$, cap 6 | Anonymous | **UNSAT**, CaDiCaL 1.9.5; independently replayed hinted RUP, 396 learned clauses |
| Equal $(8,3)$ | Anonymous | **No verdict**; stopped after 5m 14s of wall time |

The unequal-width statement is only for the specified weights, cap $6/13$,
and anonymity. The two equivariance tests at $(9,4)$ and $(11,5)$ make
no claim about ordered or anonymous non-equivariant versions. No coupled
construction is needed for the affirmative result. The no-verdict run is
recorded in the original sprint log, `anonymous-8-3.txt`. These are local finite
tests, not lower bounds for general mechanisms; a fixed finite partition
with reports restricted to unions of its atoms can, for example, be
served by a fixed $\alpha$-fraction of each atom, but this does not handle
reports that split the atoms. Under the earlier cap-two obstruction in
[`notes/bls_small_alpha.md`](../notes/bls_small_alpha.md), cap three
is the first possible cap below half for equal-width fiber tables.

## 4. Exact encoding and proof format

Each profile variable family has one Boolean per outcome with cost at most
the cap that hits both nonempty ballots. A sequential at-most-one encoder
and a single at-least-one clause select the outcome. In anonymous mode,
the swapped profiles share the same cell and DSIC for agent 1 implies
the second family by swapping the roles. The verifier still checks both.
An optional symmetry break chooses a prefix within each equal-weight
label class at the full/full cell: any solution can be renamed into this
form by a weight-preserving permutation, with no assumption of equivariance.

For each fixed opponent, a menu marks the subsets of played outcomes.
Choosing a mask marks it available, and availability propagates to
its immediate subsets. For each true ballot $a$ and relevant score
threshold $d$, every inclusion-minimal subset of $a$ weighing at
least $d$ makes the threshold available if marked by the menu. An
available threshold forbids truthful choices of score below $d$.
Thresholds guaranteed by all options are omitted. Equal widths allow
skipping singletons (hitting covers that threshold); weighted cases
keep them. Thus a profitable deviation would mark an available threshold
above the truthful score and contradict its clause. Conversely a valid
table assigns the menu variables the actual downward closure and thresholds
the actual attainable scores, satisfying the encoding. No optimum or
voting rule is assumed in the search.

[`certificates.json`](../scripts/below_half_certs/certificates.json) identifies the proof for each
certified negative instance. The small `.rup` files contain directly
replayed unit-propagation additions. For the weighted case, CaDiCaL's trace
was reduced with `drat-trim -U -L`; the resulting
[`weighted-anonymous.lrat.gz`](../scripts/below_half_certs/weighted-anonymous.lrat.gz) has only positive
RUP hints. The verifier reconstructs each used original clause by its
deterministic DIMACS input index and checks that every listed hint is unit,
ending in conflict, under the negation of the learned clause. It requires a
final empty clause. No SAT solver, native proof checker, or third-party
Python package is needed to verify the delivered bundle.

## 5. Reproduction

Run the [verifier](../scripts/search_below_half.py) from the repository root:

```sh
# All frozen witnesses, ratios and proofs (no site packages).
env -u PYTHONPATH python3 -I -S -B scripts/search_below_half.py --verify-only

# Optional fresh search; .deps is temporary and has been removed.
python3 -B -m pip install --no-cache-dir --target .deps 'python-sat==1.9.dev26'
PYTHONPATH="$PWD/.deps" python3 -B scripts/search_below_half.py 7:3 \
  --mode anonymous --backend cadical195 --conflicts 80000 \
  --witness .deps/fresh-witness.json
PYTHONPATH="$PWD/.deps" python3 -B scripts/search_below_half.py 7:3 \
  --mode anonymous-cyclic --backend g4 --proof .deps/fresh-cyclic.rup
rm -rf .deps
```

For other cases use `k:cap` or a comma-separated list of widths followed
by `:cap`. `--dimacs PATH` exports the precise CNF; `--proof PATH`
exports the solver's raw trace; `--verify-proof PATH` checks RUP or
positive-hint LRAT against regenerated clauses. Bounded search can return
`UNKNOWN`, which is not an infeasibility result. The default replay above checks the
promoted witness and certificate bundle.
