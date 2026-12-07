# 004-bls-drop-po: impossibility without Pareto optimality

**Result.** For every budget $0<\alpha<1$, a deterministic, weakly dominant-strategy truthful, position-oblivious public cake-sharing mechanism for two agents has normalized egalitarian ratio **zero**. Pareto optimality, anonymity, and a minimum-spending requirement are not assumed.

## 1. Hypotheses and interval operations

Let $I=[0,1]$ and write $|\cdot|$ for length. Reports $W_1,W_2$ are nonempty finite unions of closed nondegenerate intervals. A deterministic mechanism $M$ produces a single public finite union of intervals of length at most $\alpha$. A true type $W$ values any public output $A$ by $|A\cap W|$, including at a misreport. Truthfulness means that changing only one's own report cannot increase this utility. Position obliviousness means the ordered utility vector at the reported profile depends only on the three exact-support lengths $|W_1\setminus W_2|,|W_2\setminus W_1|,|W_1\cap W_2|$.

All cuts below are elementary. The finitely many endpoints of a finite list of interval unions partition $I$ into open intervals and finitely many points. Unions, intersections and differences are unions of these cells up to endpoints. To take any prescribed length between zero and the total length of such a set, take whole open cells in order, then a prefix of one cell as necessary. In particular, for a set $D$ inside a reservoir $V$ (up to null sets), a cut of length $c\le |V|$ from $V$ can capture exactly $\min(c,|D|)$ of $D$: take from $D$ first, then pad from $V\setminus D$. For a constructed report of positive length, close the positive-length interval components and discard isolated points. This gives a legal report with the same intersections in measure. The fixed opponent report is never changed by this operation. The proof does not require the mechanism's *output set* to be invariant under endpoint changes.

## 2. A spending cap attained at the full/full profile

Set
$$
s=|M(I,I)|.
$$
Truthfulness for agent 1 with true type $I$ and fixed report $V$ gives $|M(W,V)|\le |M(I,V)|$ for any $W,V$. Truthfulness for agent 2 with true type $I$ and fixed report $I$ gives $|M(I,V)|\le s$. Thus $s$ is an attained global cap on total spending even without Pareto optimality. We have $s\le\alpha<1$.

For every legal $V$ of length $v$, the utility of agent 2 at $(I,V)$ is exactly $\min(v,s)$. In fact, choose a legal type $V^*$ of length $v$ that captures $\min(v,s)$ of $M(I,I)$, using the interval cut above; the same amount is available to true type $V^*$ by reporting $I$. The profiles $(I,V)$ and $(I,V^*)$ have the same three support lengths, so truthfulness and position obliviousness give the lower bound also at $(I,V)$. The cap $s$ and the type length $v$ give the upper bound.

## 3. Recapture and full selection of the overlap

Call a profile *covering* if its reported union has length one. Let a covering target $(W,V)$ have overlap length $c=|W\cap V|$. For any source outcome $B=M(X,V)$ with the **same fixed opponent report** $V$, agent 1's target utility satisfies
$$
u_1(W,V)\ge |B\setminus V|+\min(c,|B\cap V|). \tag{1}
$$
To see this, construct a true report $W^*$ from the complement of $V$ and a length-$c$ cut inside $V$ capturing as much of $B$ as possible. Its exclusives and overlap have the same lengths as those of the target. Agent 1 of true type $W^*$ could report $X$ to obtain $B$. Apply truthfulness there and then position obliviousness to transfer the bound to $(W,V)$. Interchanging the roles gives the corresponding bound for agent 2. This argument uses public access to all of $B$, not just to its intersection with the deviating report.

At the target outcome $A$, write $x,y,z$ for the lengths selected from the first exclusive cell, the second exclusive cell, and the overlap, respectively. Use the target itself as the source in (1) and in its agent-2 version. Since the utility vector is $(x+z,y+z)$, this gives
$$
z\ge\min(c,y+z),\qquad z\ge\min(c,x+z). \tag{2}
$$
If $z<c$, both $x$ and $y$ must be zero. On the other hand, when $c\le s$, use $B=M(I,V)$ in (1). Section 2 gives $|B\cap V|=\min(v,s)\ge c$, so the target utility of agent 1 is at least $c$. This contradicts $x=0$ and $z<c$. We have proved
$$
\boxed{z=c\quad\text{at every covering profile with }c\le s.} \tag{3}
$$
This is full selection of the reported overlap, not full spending.

## 4. Finite propagation from disjoint profiles

Suppose the normalized egalitarian ratio is $\gamma>0$, so every agent's utility is at least $\gamma$ times her type length at every profile. In particular $\gamma\le s$, by the full/full profile. Set
$$
d=\frac{1-s}{2}>0,\qquad \delta=\gamma d>0.
$$
Choose an integer $N\ge 1$ such that $h=s/N\le\delta$, and set $\ell_i=d+ih$ for $0\le i\le N$. Consider covering profiles with report lengths $(\ell_i,\ell_j)$ for $i+j\ge N$. The overlap is $c=(i+j-N)h\in[0,s]$. Such profiles exist, for instance with reports $[0,\ell_i]$ and $[1-\ell_j,1]$. Both reports have length between $d$ and $(1+s)/2<1$. Position obliviousness fixes the ordered utility vector for these lengths at covering profiles; by (3), subtracting $c$ fixes their selected exclusive lengths $x_{ij},y_{ij}$ as well.

We show $x_{ij},y_{ij}\ge\delta$ by induction on $t=i+j-N$:

- **Base $t=0$.** The overlap is null, so each agent gets only her exclusive selection. The guarantee gives $x_{ij}\ge\gamma\ell_i\ge\delta$ and $y_{ij}\ge\gamma\ell_j\ge\delta$.
- **First exclusive at level $t\ge1$.** Both $i$ and $j$ are at least one. Keep agent 2's exact report $V$ of length $\ell_j$ fixed. Use a covering source of lengths $(\ell_{i-1},\ell_j)$; it is obtained by adjoining an overlap cut of length $c-h$ to the complement of $V$. Its outcome $B$ has $|B\setminus V|=x_{i-1,j}$ and $|B\cap V|=c-h+y_{i-1,j}\ge c$ by induction and $h\le\delta$. By (1) and (3), $x_{ij}+c\ge x_{i-1,j}+c$, so $x_{ij}\ge\delta$.
- **Second exclusive at level $t\ge1$.** Keep agent 1's exact report fixed. Use a covering source of lengths $(\ell_i,\ell_{j-1})$ with overlap $c-h$. Its selection inside the fixed report is $c-h+x_{i,j-1}\ge c$. The agent-2 version of (1) gives $y_{ij}+c\ge y_{i,j-1}+c$, hence $y_{ij}\ge\delta$.

At $(i,j)=(N,N)$ the selected overlap has length $s$ by (3), and the two exclusive cells contribute at least $2\delta>0$ in total. The public output therefore has length at least $s+2\delta>s$, contradicting Section 2. Nonnegativity of all utilities then gives normalized egalitarian ratio exactly zero. $\square$

The only use of the uniform positive ratio is on disjoint covering profiles with both report lengths at least $d$; the proof does not infer a uniform bound from merely pointwise positive utilities.

## 5. What replaces Pareto optimality in the published proof

In [Bei–Lu–Suksompong, *Truthful Cake Sharing*, Definition 4.1, Definition 4.5 and Theorem 6.2](https://arxiv.org/pdf/2112.05632), the four profiles cover the cake, so Pareto optimality forces their outcomes to have length $\alpha$. In $R^2$, agent 2 can recover all $|A^1|=\alpha$ by returning to the first report. The forced exhaustion of the budget then excludes any spending outside her new type, bounding agent 1 by the overlap length. Without Pareto optimality, truthfulness only forces agent 2 to receive at least $|A^1|$; up to $\alpha-|A^1|$ can still go outside her type. The published $R^4$ comparison also uses full spending in $R^3$ in the branch where the added overlap cut captures all of agent 2's share in $R^3$.

The proof here does not try to establish that disjoint profiles approach the spending supremum, and does not iterate the original four profiles. The full/full profile supplies the cap exactly. Recapture first forces the overlap to be selected. The triangular construction then preserves a positive exclusive amount for **each** agent all the way to overlap $s$, even if outcomes are allowed to grow or shrink between profiles.

The repository's T4 universal upper bound in [`paper/main.tex`](../paper/main.tex) concerns approximation to the optimal **unnormalized** minimum and does not give zero without position obliviousness. Its three-fiber rule is not position oblivious: on each fiber let the two agents approve all labels except $0$ and $1$, respectively, and then interchange the two missing labels. Both profiles have ordered support lengths $(1/3,1/3,1/3)$. The rule omits $1$ in both cases, reversing the two utilities $(1/3,2/3)$ and $(2/3,1/3)$.

## 6. Reproduction and formalization

Use [`verify_drop_po.py`](../scripts/verify_drop_po.py).

From the repository root, run:

```sh
python3 -B scripts/verify_drop_po.py
```

The checker uses only the standard library. It exhausts local cell-count cases for the recapture implication and checks exact rational instances of the inductive spending certificate, including $s=9/10$.

It also runs a separate exact search on $m=2,3,4$ named **indivisible** atoms, with every nonempty report allowed. Here $k$ is the budget in atoms and the search considers each possible full/full spending $s\in\{1,\ldots,k\}$. The following reductions justify searching over support histograms instead of individual public subsets:

1. One may discard selected atoms approved by neither report. This keeps truthful utilities fixed and can only lower deviation utilities. It does not change the full/full output.
2. In the atom model, for any target (not necessarily covering) the recapture bound in (1) replaces its first term by $\min(a,|B\setminus V|)$, where $a$ is the target's first exclusive capacity. Choose that many atoms in the complement of $V$, padding to size $a$. Keeping the opponent fixed, the common cut works as before. Recapturing the target outcome still gives (2), since its own exclusive take fits inside its exclusive capacity. Calibration via the full report gives utility at least $\min(c,s)$, so either $z=c$ or $z<c$ and $x=y=0$. In both cases the cap implies $z=\min(c,s)$.
3. Position obliviousness now fixes both exclusive takes per histogram. For each pair of histograms with the same opponent report size, the recapture inequality in both directions is necessary. It is also sufficient for DSIC: the two minima upper-bound the payoff of any particular deviation, regardless of where the public subset is placed. Any feasible assignment can therefore be realized by taking the required number of atoms from each cell in a fixed order.

The search imposes positive utility for both agents (equivalent to a positive worst-case ratio on this finite domain). It removes unsupported assignments by arc consistency and branches exhaustively if needed. For each satisfiable case it independently realizes the rule on all named report pairs and exhausts both agents' actual deviations. Every tested budget $k<m$ is unsatisfiable; the full-budget cases are satisfiable positive controls. Indivisible atoms are a different model: neither that search nor the rational examples substitute for the real-parameter proof.

For Lean 4, the proof reduces the geometric part to one finite-endpoint cutting lemma (arbitrary real length and padding; closing positive-length pieces changes measures only on finitely many points). The rest uses finite additivity, measure monotonicity, the two given axioms, and natural-number induction after an Archimedean choice of $N$. A Lean formalization should not assume $A$ or interval differences are legal reports verbatim, nor require literal set equality when two closed reports meet at endpoints. No Lean file or kernel result is claimed.
