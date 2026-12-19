# Monotone clique circuits, oracle wires and limited negations

**Joshua Nunley** · Research preprint · 19 December 2026 · v0.1.0

[Paper (PDF)](paper/paper.pdf) · [Readable text](paper/paper.md) · [Verification](VERIFY.md) · [Results](metadata/results.json) · [Citation](CITATION.cff)

Given an $n$-vertex graph, does it have a clique on $\lfloor n/2\rfloor$ vertices? Suppose each gate can apply **any nondecreasing function of two real numbers**. The circuit can use unlimited precision, share intermediate results, and toss coins. If it succeeds with probability at least $2/3$ on every graph, it needs

$$
2^{\Omega(n^{2/3})}\quad\text{gates.}
$$

Here $n$ counts vertices. The input length is $N=\binom n2$. Allowing gates to inspect $n$ real values at once still requires $2^{\Omega(\sqrt n)}$ gates.

**AI disclosure.** OpenAI Codex contributed substantially to the mathematics, formalization and text. [AI_USE.md](AI_USE.md) describes the process and review. Independent human verification and peer review are outstanding.

## The results

All randomized bounds use finite mixtures, worst-case error at most $1/3$ and worst-case resource budgets. Write $t$ for ordinary fan-in and $s$ for gate count.

* **Real gates.** With $L=1+\lfloor\log_2 s\rfloor$, taking $L=1$ at zero, the [graph inequality](lean/Main.lean) is $\lfloor n/2\rfloor^2 < 2^{148}L^2\max(L,t)$. The [same file](lean/Main.lean) treats arbitrary clique sizes and uniform hypergraphs.
* **Extra Boolean gates.** Allow arbitrary monotone Boolean functions of individually thresholded signals. If $\max(L,t)\le n^\alpha$ for fixed $\alpha<2/3$, the [sum of the fan-ins](lean/Enhanced.lean) of these special gates must be $\Omega(N)$. This is sharp in order since one such gate can read the whole input.
* **Adaptive computation.** Allow $d$ threshold branches per path. Put $L_*=\max(t,1+\lfloor\log_2(s+d)\rfloor)$ with $t\ge2$. In the same exponent range, $N=O_\alpha(2^d(m+L_*^2))$ for $m$ special wires per path. [The bound includes inverters](lean/BranchBound.lean). For example $\lfloor\log_2 n\rfloor$ inverters, bounded ordinary fan-in and no special gates still require size $2^{\Omega(\sqrt n)}$.
* **Smaller cliques.** For $K/\log n\to\infty$ and $K\le n/2$, polynomial size, ordinary fan-in $O(\log n)$ and no special gates require [at least](lean/ShortClique.lean) $\log_2 N-2\log_2\log_2 N-O(1)$ branches or inverters. The explicit cutoff in this construction is extremely large.

## How the proof works

A hard test asks for one enabled symbol in each row, subject to a common sum constraint. Split a symbol into two chunks. A single edge can now represent any of the pairs of chunks. A short circuit verifies the collective constraint, and a clique certifies the entire computation. To use many tests in one graph, arrange the requested pairs in induced matchings. A separate counting argument shows why [one test](lean/RealLimits.lean) and [many successive tests](lean/Capacity.lean) both have limits.

**What is sharp?** The special-wire cost and, in the range of Section 13, the guaranteed number of steps of the specified adaptive tests are sharp up to constants. The same order holds in expectation when the procedure can randomize and decide when to stop, drawing each negative sample from its specified law. The circuit size bound still has a gap to the elementary $2^{O(n)}$ upper bound. No separation of unrestricted complexity classes follows.

[Sheshadri](https://arxiv.org/abs/2608.07611v2) already proved the polynomial-size Boolean half-clique negation bound and developed the DNF comparison and packing strategy. [Nistal](https://aixiv.online/abs/2612.06097) treats weighted approximation and wide real gates for a span problem. The [prior-work discussion](paper/paper.md#2-relation-to-earlier-bounds) separates these inputs from the clique bounds here. No priority claim.

## Check the proofs

~~~sh
lake exe cache get
bash scripts/verify.sh
python3 scripts/examples.py
~~~

Lean 4.33.1 · Mathlib v4.33.1 · 46 modules · 811 axiom reports

[Build log](evidence/lean.log) · [Audit guide](VERIFY.md) · [Small examples](evidence/examples.log) · [Standalone pdfLaTeX source](paper/paper.tex)
