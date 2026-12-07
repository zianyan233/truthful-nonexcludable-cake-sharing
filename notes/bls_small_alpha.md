# 005-bls-small-alpha — deterministic, non-excludable cake sharing

## Result

**Yes for every budget $1/2\le\alpha<2/3$.** A verified anonymous six-label rule with at most three kept labels per fiber achieves normalized egalitarian ratio **$1/4$** and raw egalitarian approximation at least **$1/4$**. The analogous five-label search gives a separate anonymous rule at $\alpha=3/5$ with normalized ratio **$1/3$** and raw approximation at least **$1/3$**; both bounds continue to hold at larger budgets. These are guarantees for the supplied rules, not optimization claims.

**The range $0<\alpha<1/2$ remains open in this report**, for both benchmarks in the unrestricted continuum model. In the equal-width local model, cap one is impossible as soon as there are two labels, and cap two is impossible for **every $k\ge4$**, even with variable output size and no anonymity constraint. This does not imply a general half-budget threshold: for example, it does not settle cap three at seven labels.

The starting points are the T4 discussion in [the repository paper](../paper/main.tex) and §§6–8 of [the theory notes](../notes/t3_t4_theory.md). [Bei–Lu–Suksompong, arXiv:2112.05632, §6](https://arxiv.org/pdf/2112.05632) require **both** Pareto optimality and position obliviousness in Theorem 6.2. The repository paper's universal bound on the raw approximation does not assume them, but is strictly positive and does not decide existence below $1/2$.

## 1. Exact finite search and frozen constructions

The inputs are pairs of approval ballots $a,b\subseteq[k]$, **including empty ballots** because either report can be absent from a particular fiber. An outcome $s$ can be any subset with $|s|\le m$, subject to intersecting every nonempty ballot at the profile. Utility is $v(a,s)=|a\cap s|$. For anonymous search, the two orders of each profile are represented by one output cell. Unrestricted search leaves both positions independent; it does not require that the returned rule be asymmetric.

| $k$ | $m$ | $m/k$ | Anonymous | Unrestricted |
|---:|---:|---:|:---|:---|
| 3 | 1 | $1/3$ | No | No |
| 4 | 2 | $1/2$ | No | No |
| 5 | 2 | $2/5$ | No | No |
| 5 | 3 | $3/5$ | Yes ($1/3$) | Yes ($1/5$) |
| 6 | 2 | $1/3$ | No | No |
| 6 | 3 | $1/2$ | Yes ($1/4$) | Yes ($1/4$) |
| 3 | 2 | $2/3$ | Yes ($1/2$) | Yes ($1/3$) |

Positive entries are the **exact minimum local normalized shares** of the supplied witnesses, not the best achievable shares. In particular the worse entries in the unrestricted column do not mean anonymity improves the optimum; the runs simply returned different witnesses. The repository's explicit three-fiber rule also independently checks out at $1/2$.

**Defining the new rules.** Use [kfiber_witnesses.json](../scripts/kfiber_witnesses.json). For a key such as `6,3:anonymous`, the array has $2^{2k}$ entries. Number labels $0,\ldots,k-1$, encode each set by the sum of $2^j$ over its labels, and return the mask at index $2^k a+b$. This is a frozen lookup table, not a call to an optimizing solver at play time.

**Why the search is exact.** Each profile has one Boolean per allowed output and a sequential exactly-one constraint. For each agent and fixed opponent, selecting an output at any report forces that output into that agent's menu. If a menu contains any outcome giving a true type score at least $d$, a threshold Boolean forbids that type's truthful cell from choosing below $d$. Thresholds at or below the minimum truthful option need no clause, and thresholds above the maximum feasible utility are irrelevant. Thus any model implies all DSIC constraints. Conversely, any valid table sets the auxiliary menu and threshold variables to the actual menu membership and actual attainable-score thresholds, satisfying the formula. Positivity and budget are built into the output lists, not derived from a solver's numerical tolerances.

The independent verifier does not use the SAT clauses: it converts the masks to sets and checks the outcome cap, anonymity when required, every truthful coverage requirement, every unilateral deviation including the empty report, and the minimum share as a rational number. The six-label verifier checks $2(2^6)^3=524{,}288$ inequalities per table. The negative entries have separate mathematical proofs below.

## 2. Continuum construction and proof

For $0\le t<1/k$ use the fiber $\{t+j/k:0\le j<k\}$. A report $W$ induces ballot $a_W(t)=\{j:t+j/k\in W\}$. Apply the finite table to both ballots and keep the points with selected labels. To make the public output canonical and admissible, split the parameter interval at all translated report endpoints and at its own endpoints. Use the constant ballots on each resulting open interval, take the corresponding positive-length translated intervals, and close their union. There are finitely many pieces; closure only changes finitely many points. There are no isolated points added by this convention.

For a fixed opponent and any legal unilateral deviation, use the true ballot inside the utility calculation. Finite DSIC bounds the deviating payoff by the truthful payoff for almost every $t$. Integration therefore gives continuum weak DSIC. The outcome measure is $\int |s(t)|\,dt\le m/k$, and if each finite nonempty ballot retains relative count at least $r>0$, then
$$
  |A\cap W_i|=\int |a_{W_i}(t)\cap s(t)|\,dt
          \ge r\int |a_{W_i}(t)|\,dt=r|W_i|.
$$
This also makes the outcome nonempty. Every witness can be used at a larger allowed budget without changing the rule. Anonymous tables yield the same closed output under an agent swap. For exactness of the normalized guarantee, realize a finite minimizing profile on one short parameter subinterval and let the focal agent approve nowhere else. If the opponent's ballot there is empty, give the opponent a nonempty report on a disjoint parameter subinterval. Locality preserves the focal payoff, and that agent's ratio equals the table minimum.

For the independent raw benchmark, write $E_\alpha^*=\sup_{|A'|\le\alpha}\min_i|A'\cap W_i|$. It is positive: select a small positive-length part of each report, using at most $\alpha/2$ for each. Since $E_\alpha^*\le\min_i|W_i|$, the same $r$ is a lower bound for $\min_i|A\cap W_i|/E_\alpha^*$. No converse between the two guarantees is asserted. These lifted rules need not be Pareto optimal: take both reports to approve all labels on one interval of parameter length $h$ with $0<kh<\alpha$. Selecting that entire reported cake is feasible and strictly benefits both versus a cap $m<k$. The analysis does not impose position obliviousness. For example, in the frozen anonymous six-label rule the mask profiles `(1,10)` and `(1,12)` have the same exclusive and common counts $(1,2,0)$ but produce outcomes `9` and `13` with utilities $(1,1)$ and $(1,2)$. Realize each profile on an interval of parameter length $h$ with both reports empty elsewhere; the support measures match and the utility vectors differ by $h$ in the second coordinate.

## 3. Complete local impossibility proofs

**Cap one.** Two distinct singleton ballots require both labels in a single output. This contradicts cap one without any incentives or anonymity assumptions.

**Cap two on four labels.** The following is a finite elimination proof using only hit-both and two-way DSIC. The table below is the proof certificate; it does not rely on a solver's UNSAT response. Write sets as masks using singleton values $1,2,4,8$; when comparing masks as sets use $v(a,x)=\operatorname{popcount}(a\mathbin{\&}x)$. Only ballots $1,\ldots,14$ are needed. At each profile $p=(a,b)$ start with the domain
$$
D_p=\{x\in\{1,2,3,4,5,6,8,9,10,12\}:a\mathbin{\&}x\ne0,\ b\mathbin{\&}x\ne0\}.
$$
In particular $D_{(3,12)}=\{5,6,9,10\}$. Relabeling within each of the disjoint pairs $3$ and $12$ leaves that profile fixed and sends any of these four outcomes to $5$. This relabels a hypothetical rule and its entire domain; it does **not** assume label symmetry of the rule. Set $D_{(3,12)}=\{5\}$ without loss of generality.

Each line `a b x c d` below deletes $x$ from $D_{(a,b)}$ using $q=(c,d)$. The two profiles share exactly one ballot, so let $p_i,q_i$ denote the changing agent's two types. Scan the **current** $D_q$. The deletion is justified if for each $y\in D_q$ at least one of
$$
 v(p_i,x)<v(p_i,y),\qquad v(q_i,y)<v(q_i,x)
$$
holds. In that event assigning $x$ at $p$ would make one of the two true types want to report the other, no matter which still-allowed outcome is assigned at $q$. Thus deletions preserve every hypothetical solution by induction. For instance the first line deletes $3$ at $(3,5)$: second-agent true ballot $5$ values outcome $3$ at one, and could instead induce outcome $5$ at $(3,12)$ and get two.

```text
3 5 3 3 12
5 12 12 3 12
2 5 3 3 5
5 8 12 5 12
5 10 12 5 12
6 5 5 2 5
14 5 5 2 5
6 1 5 6 5
14 1 5 14 5
5 9 5 5 8
5 11 5 5 8
4 9 5 5 9
4 11 5 5 11
6 3 6 6 1
6 11 6 6 1
4 3 6 6 3
12 3 6 6 3
14 3 6 6 3
4 11 6 6 11
12 9 9 4 9
14 9 9 4 9
12 3 9 12 9
12 11 9 12 9
12 11 10 4 11
12 2 10 12 11
12 3 10 12 11
5 3 3 4 3
5 10 3 5 3
12 5 12 12 3
14 1 9 14 9
8 5 12 12 5
12 6 12 12 2
8 6 12 12 6
14 3 10 14 1
8 3 10 14 3
9 5 5 8 5
11 5 5 8 5
9 4 5 9 5
11 4 5 11 5
11 6 6 8 6
11 4 6 11 6
9 3 3 8 3
9 2 3 9 3
9 12 9 9 4
11 12 9 9 12
11 12 10 11 4
2 12 10 11 12
9 10 9 9 2
5 10 9 9 10
6 12 12 2 12
6 8 12 6 12
6 10 12 6 12
6 10 2 5 10
6 10 3 5 10
6 10 10 5 10
6 10 6 6 8
```

For an independent check of all arithmetic, `verify_obstructions()` reconstructs the domains from sets, checks each strict inequality disjunction against **every** still-possible support outcome, and applies the deletion. The initial domain at $(6,10)$ is $\{2,3,6,10,12\}$; the final five lines delete all five elements. This is a contradiction.

**Cap two for all larger $k$.** Restrict both ballots to the same four chosen labels and intersect every output with those four labels. This preserves hits, the cap, and the utilities of every considered true type under every considered deviation. It would give the impossible four-label rule. This argument covers variable sizes $0,1,2$, and neither it nor the certificate requires anonymity. The cap proofs also do not depend on handling empty ballots, so omitting locally empty profiles cannot evade them.

## 4. Nonuniform costs and coupled allocation

**Unequal-label widths.** For an unequal partition into intervals of lengths $w_j>0$ summing to one, a linear correspondence sends the common parameter $t\in[0,1)$ to the point at relative position $t$ in each interval. Utilities and budget then become **weighted**: for a kept mask $s$, the cost is $\sum_{j\in s}w_j$ and the payoff to $a$ is $\sum_{j\in a\cap s}w_j$. The proof in §2 applies verbatim using these scores and their integrals. The script can use integer weights and cap (normalize by the sum of weights), so it does not mistake a count-DSIC rule for a width-DSIC rule.

A necessary condition for that model is $\alpha\ge w_{(1)}+w_{(2)}$, the sum of the two largest widths: their two distinct singleton ballots must be simultaneously hit. This is at least $2/k$ by averaging the two largest versus all widths. Hence unequal widths cannot give a local rule below $1/2$ with at most four labels (for one label, the cost to hit it is one), or below $2/3$ with three. This argument does not resolve genuinely weighted higher-label designs. A bounded check at weights $(2,2,2,2,2,2,1)$ and cap $6$ (budget $6/13$) yielded no witness. We do not use that run as a certified impossibility. At equal weights, the bounded $(7,3)$ search returned UNKNOWN in both modes. Using several disjoint physical districts to mix *these verified rules* also cannot average their spending below $1/2$: their maximum local sizes cost at least half in each district, and the maximizing ballots on the districts can be prescribed simultaneously with finite interval unions. If a maximizing profile leaves an agent globally empty, pad that report in a subinterval of arbitrarily small length, leaving all other local outputs unchanged. This is a statement about disjoint deployment, not about mechanisms that coordinate choices across districts.

**A two-scale construction at $4/9$ fails incentives.** Use nine equal labels grouped consecutively into three blocks of three. Apply the repository's three-fiber rule to block ballots formed by OR (a voter approves a block if it approves any label in it). In each of the two selected blocks, apply the same rule to its three labels. This always keeps four labels; every nonempty ballot is hit because at least one of its approved blocks and then at least one of its approved labels in that block is kept. But under true ballots $a=\{0,1,3\},b=\{6\}$ the chosen labels are $\{3,5,6,8\}$; when agent 1 reports $\{0,1\}$ instead, the selected labels become $\{0,1,6,8\}$. For manual evaluation, the outer ballots in mask notation are $(3,4)$ before and $(1,4)$ after, with outer kept masks $6$ and $5$; the within-block kept masks in the chosen blocks are respectively $(5,5)$ and $(3,5)$. True utility increases from one to two labels. Taking these ballots on the full nine-fiber parameter interval gives legal closed reports and a continuum deviation from $1/9$ to $2/9$. The checker verifies these outcomes and utilities exactly. The example is a failure of this particular composition, not a barrier to other hierarchical or non-local designs.

Neither a global budget nor a relaxed support profile requires a general mechanism to make independently feasible indivisible choices in every fiber. In particular the proof of §3 cannot be applied to a continuum mechanism by arbitrarily rounding outputs on four pieces; rounding need not preserve DSIC or positivity. No universal zero bound below $1/2$ follows from our results.

Use [`search_kfiber.py`](../scripts/search_kfiber.py).

## 5. Reproduction

With Python 3.10+ and python-sat installed, run:

```sh
python3 -B scripts/search_kfiber.py
```

Without python-sat, run `python3 -B scripts/search_kfiber.py --verify-only` to check the frozen tables and the obstruction certificate using only the standard library. The search run checks its fresh solutions and also independently rechecks the frozen tables; the printed ratios describe the latter. Here a reported certificate covers the default UNSAT cases. For other model parameters an optional raw solver verdict is not a mathematical certificate. The solver tested for the default run was python-sat 1.9.dev26 (Glucose 4). To install it in a temporary directory outside the repository, use:

```sh
deps=$(mktemp -d)
python3 -B -m pip --no-cache-dir install --target "$deps" 'python-sat==1.9.dev26'
PYTHONPATH="$deps" python3 -B scripts/search_kfiber.py
```

For constrained witness search use, for example, `python3 -B scripts/search_kfiber.py --backend cadical195 --min-ratio 1/4 6,3`. The standalone search syntax for further equal-weight or unequal-width tests is shown by `python3 -B scripts/search_kfiber.py --help`; `--conflicts` permits bounded exploratory searches without treating UNKNOWN as a verdict.
