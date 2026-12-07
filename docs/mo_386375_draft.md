Yes. The maximum in (d) can be attained at the truth for every opposing report, with positive length for both agents.

Set $r=1/100000$. Enumerate the rationals and put a window of width $r/2^{j+1}$ immediately to the right of the $j$th rational, intersecting it with $[0,1]$. The union $P$ of these windows has length at most $r$. Every nondegenerate interval meets a window in positive length, and the widths tend to zero, so every positive-length finite interval union has a best window by overlap.

Given $A,B$, let $C=A\cap B$. Take the leftmost $\min(2r,|C|)$ units of $C$. From each exclusive part take as much as possible from its best window, up to the quota $(r-|C\setminus P|)_+/2$. Close the positive-length pieces at the end. This is symmetric and spends at most $2r<1/10000$. Indeed, when the quota is positive, the common length is at most $|C\setminus P|+r$, and the two quotas bring the sum to at most $2r$. Both agents benefit from the common slice if it has positive length. Otherwise both get a positive window slice.

For (d), fix $B$. If the truthful common slice reaches $2r$, this already matches the largest possible payoff. Otherwise truth selects all of $C$. If a false report hides $h$ units of common cake outside $P$, those units disappear from the public output. The quota rises by at most $h/2$. Outside $B$, true utility can only come from one window, so it is bounded by the new quota and by the original best overlap with $A\setminus B$. Truth attains the smaller of the original quota and that overlap. The gain outside $B$ therefore cannot cover the common loss.

A dyadic tree version makes the rule exact and polynomial-time for rational endpoints and budget. A normalized outside-pool charge cancels the infinite product on whole tree cells, and continued fractions let odd-depth windows capture rational endpoints after finitely many steps.

Truth cannot be the unique maximizer in general. Take the true set to be $f([0,1],B)$. Reporting the whole interval already gives that type all the utility it can get. The window rule's worst-case welfare ratios are both zero. A buffered scan brings the utilitarian ratio arbitrarily close to one, while every deterministic truthful rule has an egalitarian ratio bounded away from one at each fixed budget below one.

[GitHub repository](REPLACE_WITH_REPOSITORY_URL) · [Lean 4 proof](REPLACE_WITH_LEAN_FILE_URL)

AI tools assisted the research and drafting, and the Lean 4 kernel checked the baseline construction above.
