**Subject:** Follow-up to *Truthful Cake Sharing*: fairness without blocking

Dear Professors Bei, Lu, and Suksompong,

I’m writing to share some partial results on the question in §7 (Conclusion) of the [arXiv version of *Truthful Cake Sharing*](https://arxiv.org/abs/2112.05632) (AAAI 2022; [*Social Choice and Welfare*, 2025](https://doi.org/10.1007/s00355-023-01503-0)): can a truthful mechanism without blocking guarantee a positive egalitarian ratio if Pareto optimality or position obliviousness is dropped? Using your normalization, I obtain the following:

- **Drop Pareto optimality alone ($n=2$).** For every $0<\alpha<1$, the worst-case egalitarian ratio is still zero. An elementary cap-and-recapture triangle proof uses the spending cap attained when both agents report the whole cake.
- **Drop position obliviousness alone ($n=2$).** For $2/3\le\alpha<1$, a deterministic, anonymous, Pareto-optimal three-tier scan is weakly DSIC and has exact normalized ratio $1/2$. Existence with Pareto optimality below $2/3$ remains open in this work.
- **Drop both ($n=2$).** Deterministic, anonymous, weakly DSIC rules on six- and five-point fibers achieve exact normalized ratios of $1/4$ for $\alpha\ge 1/2$ and $1/3$ for $\alpha\ge 3/5$, respectively, with the same lower bounds for the raw egalitarian approximation ratio. No weakly DSIC local rule keeping at most two points per $k$-point fiber can guarantee a positive ratio for any $k\ge 4$.
- **Three or more agents.** For every $\alpha<1$, no measurable $k$-fiber-local rule with $k\le n+1$ can be weakly DSIC and guarantee a positive normalized ratio; the omit-one rule class also fails for $k\in\{n+1,n+2\}$. Without either axiom, the case $\alpha<1/2$ for two agents and the existence question for unrestricted mechanisms with $n\ge 3$ remain open in this work.

The [GitHub repository](https://github.com/zianyan233/truthful-nonexcludable-cake-sharing) and [preprint source](https://github.com/zianyan233/truthful-nonexcludable-cake-sharing/blob/main/paper/main.tex) give the background. AI tools assisted the research, implementation, and drafting; the non-PO position-oblivious impossibility (alongside our earlier baseline and bounds) is kernel-checked in Lean 4, while the remaining new results use mathematical arguments supported where applicable by exact finite checks and independently replayed refutation certificates.

I’d be grateful for any comments or pointers to related work on non-position-oblivious, non-excludable cake sharing. Thank you for your time.

Best regards,  
Yuanhongde Wang  
[Affiliation, if applicable] · [Email]
