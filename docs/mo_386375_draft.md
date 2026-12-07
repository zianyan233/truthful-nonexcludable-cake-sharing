Yes, such a function exists.

### Construction

Fix $r = 10^{-5}$ (so $2r = 2 \cdot 10^{-5} < 0.0001$), and let $|\cdot|$ denote Lebesgue measure. Fix an enumeration $(q_j)_{j \ge 1}$ of $\mathbb{Q} \cap [0,1)$, and for each $j \ge 1$ define the closed window
$$W_j = \bigl[q_j,\, \min(1,\, q_j + r/2^j)\bigr].$$
Set $P = \bigcup_{j \ge 1} W_j$. Then $|P| \le \sum_{j=1}^\infty r/2^j = r$.

For any finite union of intervals $S \subseteq [0,1]$ with $|S| > 0$, $S$ contains a nondegenerate open interval $(u,v) \subseteq [0,1]$, which contains some $q_j$, so $|S \cap W_j| > 0$. Since $|W_j| \le r/2^j \to 0$, only finitely many $j$ attain at least this overlap; hence $\max_{j \ge 1} |S \cap W_j| > 0$ is attained, and we let $j^*(S)$ be the **smallest** index attaining the maximum.

For any finite union of intervals $D \subseteq [0,1]$ and any $t \ge 0$, define $\operatorname{pref}(D, t)$ to be $\varnothing$ if $\min(t, |D|) = 0$, and otherwise let
$$z = \inf\bigl\{x \in [0,1] : |D \cap [0,x]| \ge \min(t, |D|)\bigr\}$$
and take the union of the closures of the nondegenerate connected components of $D \cap [0,z]$. Then $\operatorname{pref}(D,t)$ is either $\varnothing$ or an element of $\mathcal{U}$, has measure $\min(t, |D|)$, and differs from $D \cap [0,z]$ by at most finitely many endpoints.

Now given $A, B \in \mathcal{U}$, let $C = A \cap B$, $S_A = A \setminus B$, $S_B = B \setminus A$, and define the quota
$$q(C) = \frac{1}{2}\max\bigl(0,\, r - |C \setminus P|\bigr).$$
Define three pieces:
- $Y_C = \operatorname{pref}(C,\, 2r)$,
- $Y_A = \operatorname{pref}\bigl(S_A \cap W_{j^*(S_A)},\, q(C)\bigr)$ if $|S_A| > 0$, and $Y_A = \varnothing$ if $|S_A| = 0$,
- $Y_B = \operatorname{pref}\bigl(S_B \cap W_{j^*(S_B)},\, q(C)\bigr)$ if $|S_B| > 0$, and $Y_B = \varnothing$ if $|S_B| = 0$.

Set
$$f(A, B) = Y_C \cup Y_A \cup Y_B.$$

### Verification

- **Symmetry (a):** Since $C$ and $q(C)$ are symmetric in $A$ and $B$, swapping $A$ and $B$ simply swaps $Y_A$ and $Y_B$, so $f(A,B) = f(B,A)$.

- **Measure bound (b):** If $q(C) = 0$, then $Y_A = Y_B = \varnothing$ and $|f(A,B)| = |Y_C| \le 2r$. If $q(C) > 0$, then $|C \setminus P| < r$, so
  $$|C| = |C \setminus P| + |C \cap P| \le |C \setminus P| + |P| \le |C \setminus P| + r < 2r.$$
  Hence $|Y_C| = |C| \le |C \setminus P| + r$, while $|Y_A|, |Y_B| \le q(C) = (r - |C \setminus P|)/2$, giving
  $$|f(A,B)| \le |Y_C| + |Y_A| + |Y_B| \le (|C \setminus P| + r) + (r - |C \setminus P|) = 2r < 0.0001.$$

- **Positivity (c) and membership in $\mathcal{U}$:** If $|C| > 0$, then $|f(A,B) \cap A| \ge |Y_C| = \min(2r, |C|) > 0$. If $|C| = 0$, then $q(C) = r/2 > 0$ and $|S_A| = |A| > 0$, so $|S_A \cap W_{j^*(S_A)}| > 0$ and $|f(A,B) \cap A| \ge |Y_A| = \min(q(C), |S_A \cap W_{j^*(S_A)}|) > 0$. In particular, $f(A,B)$ is a nonempty finite union of closed nondegenerate intervals, so $f(A,B) \in \mathcal{U}$.

- **Maximization at $X = A$ (d):** Fix $A, B \in \mathcal{U}$ and let $X \in \mathcal{U}$ be arbitrary. Write $C = A \cap B$, $C' = X \cap B$, and $Y' = f(X,B) = Y'_{C'} \cup Y'_X \cup Y'_B$.

  *Case 1: $|C| \ge 2r$.* Then $|f(A,B) \cap A| \ge |Y_C| = 2r$, whereas $|Y' \cap A| \le |Y'| \le 2r$ by (b).

  *Case 2: $|C| < 2r$.* Let $V = \max_{j \ge 1} |(A \setminus B) \cap W_j|$ (or $0$ if $|A \setminus B| = 0$). Under $X = A$, $Y_C$ agrees with $C$ up to finitely many endpoints, and $Y_A \subseteq A \setminus B$ (up to endpoints) has measure $\min(q(C), V)$, so
  $$|f(A,B) \cap A| \ge |C| + \min\bigl(q(C),\, V\bigr).$$
  Now let $h = |(C \setminus P) \setminus X|$. Decompose $|Y' \cap A| = |Y' \cap C| + |Y' \cap (A \setminus B)|$:
  1. **On $C = A \cap B$:** Up to finitely many endpoints, $Y'_{C'} \subseteq X \cap B$, $Y'_X \subseteq X \setminus B$, and $Y'_B \subseteq P$. Therefore none of the three pieces can meet $(C \setminus P) \setminus X$ in positive measure (in particular, $B$'s exclusive slice cannot recover points of $C \setminus X$ that lie outside $P$). Hence
     $$|Y' \cap C| \le |C| - h.$$
  2. **On $A \setminus B$:** Up to endpoints, $Y'_{C'}$ and $Y'_B$ lie in $B$, while $Y'_X$ has measure at most $q(C')$ and lies inside a single window $W_k$. Thus
     $$|Y' \cap (A \setminus B)| \le |Y'_X \cap (A \setminus B)| \le \min\bigl(q(C'),\, |(A \setminus B) \cap W_k|\bigr) \le \min\bigl(q(C'),\, V\bigr).$$
  3. **Quota bound:** Since $(C \setminus P) \cap X \subseteq C' \setminus P$, we have $|C' \setminus P| \ge |C \setminus P| - h$, and therefore $q(C') \le q(C) + h/2$.

  Combining these three inequalities yields
  $$|Y' \cap A| \le (|C| - h) + \min\bigl(q(C) + \tfrac{h}{2},\, V\bigr) \le |C| + \min\bigl(q(C),\, V\bigr) - \frac{h}{2} \le |f(A,B) \cap A|.$$

---

### Remarks

- **Formal verification:** The construction above has been formally verified in Lean 4 (using only the standard axioms `propext`, `Classical.choice`, `Quot.sound`, with no `sorry`): [Lean 4 proof](https://github.com/zianyan233/truthful-nonexcludable-cake-sharing/blob/main/lean/MO386375.lean).
- **Further results:** In the language of fair division, this is *non-excludable truthful cake sharing* (cf. Bei, Lu, and Suksompong, *Truthful Cake Sharing*, AAAI 2022 / *Social Choice and Welfare* 2025, where imposing position obliviousness and Pareto optimality rules out positive uniform normalized egalitarian guarantees). Replacing the rational enumeration with a fixed dyadic tree of windows gives an exact polynomial-time mechanism for every budget $\varepsilon \in (0,1)$ on rational inputs. On the other hand, strict maximization ($|f(X,B) \cap A| < |f(A,B) \cap A|$ for $X \neq A$) is impossible at any budget below $1$ (take $A = f([0,1], B)$ and compare $X = [0,1]$). Full details are in the [GitHub repository](https://github.com/zianyan233/truthful-nonexcludable-cake-sharing) and [preprint](https://github.com/zianyan233/truthful-nonexcludable-cake-sharing/blob/main/paper/main.pdf).

*Disclosure: AI tools assisted the research, formalization, and drafting; I have checked the proof above, and the baseline construction is kernel-checked in Lean 4.*
