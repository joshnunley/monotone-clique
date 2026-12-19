# Monotone clique circuits, oracle wires and limited negations

**Joshua Nunley** · Research preprint · 19 December 2026 · v0.1.0

**Abstract.** An $n$-vertex graph is given by its $N=\binom n2$ edge bits. A randomized circuit deciding whether it contains a clique of size $\lfloor n/2\rfloor$, using arbitrary coordinatewise nondecreasing real gates of fan-in at most $t$, has size

$$
  2^{\Omega(\min\{n^{2/3},\,n/\sqrt t\})}
$$

when the exponent tends to infinity. The bound permits free real constants, unrestricted precision, arbitrary depth and worst-case error $1/3$. For fixed uniformity $\delta\ge2$ the corresponding exponent is $\min\{n^{\delta/(\delta+1)},n/t^{1/\delta}\}$.

We also allow arbitrary monotone Boolean gates on thresholded real wires. If $\log_2 s,t\le n^\alpha$ for fixed $\alpha<2/3$, the total fan-in of these extra gates must be $\Omega(N)$. This order is sharp. With $d$ adaptive threshold branches the tradeoff becomes

$$
 N=O_\alpha\!\left(2^d\left(m+\max\{t,1+\log_2(s+d)\}^2\right)\right),
$$

where $s$ counts ordinary and extra gates and $m$ counts extra wires on a path. A second construction retains the polynomial-size negation bound $\log_2 N-2\log_2\log_2 N-O(1)$ for every clique size $K$ with $K/\log n\to\infty$ and $K\le n/2$. The Boolean half-clique case is due to Sheshadri.

The proof represents each choice in a constrained transversal by several vertices and checks all its equations with a short Boolean certificate. Two obstructions quantify the cost of this representation. In the small-clique construction the guaranteed depth of the resulting test trees is optimal up to absolute constants even if the next test can depend on all previous negative answers.

**AI disclosure.** OpenAI Codex contributed substantially to the mathematical arguments, Lean formalization, software and manuscript. The [repository](https://github.com/joshnunley/monotone-clique) records the proof scope, verification and AI review. Independent human verification remains open.

**Reading guide.** Sections 1 and 2 give the bounds and their relation to earlier work. Sections 3–5 prove the real circuit estimate, Sections 6–8 construct the clique projection, and Sections 9–11 treat extra gates and branches. Sections 12–14 pack independent tests and prove the limitations. Section 15 connects the statements to the verified files.

## 1. What the bounds measure

The input to $\mathrm{CL}_{n,K}^{(\delta)}$ is a subset of the $\delta$-element sets of an $n$-element set. The output is one if some $K$-set contains all its $\delta$-edges. Write $\mathrm{CL}_{n,K}$ for graphs, $H_n$ for $\mathrm{CL}_{n,\lfloor n/2\rfloor}$ and $N=\binom n2$. In particular powers of $n$ refer to vertices. All logarithms are binary. Put $\ell(s)=1+\lfloor\log s\rfloor$ for positive integers $s$, and $\ell(0)=1$.

### Resources

* **Ordinary gates** apply any coordinatewise nondecreasing function $\mathbb R^u\to\mathbb R$ with $u\le t$. Input bits are real zeroes and ones. All real constants are free. The output compares an available real signal with a constant, using $\ge$. No continuity, size of description, bit complexity or computability is required of a gate.
* **Special gates** compare their incoming real signals with separately chosen constant thresholds, apply any monotone Boolean function to the bits and return zero or one. These gates can be interleaved with ordinary ones. Charge $m$ for their total input multiplicity, even if a signal is used several times. Both kinds of gate count towards $s$. One may think of a special gate as a monotone Boolean oracle.
* **Branches** test whether an available signal is at least a constant and continue on one of two paths. Earlier signals remain available. Branches are charged to $d$. Each path has bounds $s,m,d$. In a straight-line circuit an **inverter** complements a threshold comparison. One inverter can be replaced by a branch, duplicating the continuation with a different constant in each copy. The bounds apply to these circuits as well.
* **Randomization** is a finite probability distribution with nonnegative real weights on computations satisfying the budgets separately. Success probability is at least $2/3$ on every input. A deterministic exact circuit is a point mass. Fan-out and depth are unrestricted. The proofs use one-sided differences of acceptance probabilities and never assume that choosing good coins once works on all inputs.

### Main statements

**Theorem 1 (real gates).** With ordinary gates alone, put $L=\ell(s)$ and $M=\max\{L,t\}$. For every $\delta\ge2$ and $0\le K\le n$,

$$
 \min\{K,n-K\}^{\delta} < (2^{68}\delta^6)^\delta L^\delta M.
 \tag{1}
$$

In fact either $\min\{K,n-K\}<2^{36}L(\lfloor\log M\rfloor+61+\delta)^6$ or $(n-K)^\delta<(2^{17}L\delta)^\delta\,2^{61}M$. For $H_n$, (1) reads $\lfloor n/2\rfloor^2<2^{148}L^2 M$. Taking the two possible maxima gives the exponents in the abstract. Even $t=n$ gives $2^{\Omega(\sqrt n)}$ for graphs. Binary AND and OR are min and max.

**Theorem 2 (wire cost).** For $H_n$, fix $\alpha<2/3$ and suppose $\max\{t,\ell(s)\}\le n^\alpha$. Without branches, for all sufficiently large $n$,

$$
 n^2\le 2^{111}\,(6\cdot2^{8300})\,m.
 \tag{2}
$$

The constant is independent of $\alpha$. The cutoff depends on $\alpha$. A single special gate reading the $N$ edge bits computes $H_n$, so the order in (2) is exact. In particular, even when the special gates have arbitrary descriptions, a sublinear fraction of the input length in special wires cannot suffice at this scale.

**Theorem 3 (adaptive cost).** Let $t\ge2$, $L_*=\max\{\ell(s+d),t\}$. For $H_n$ and $L_*\le n^\alpha$ with fixed $\alpha<2/3$,

$$
 n^2=O_\alpha(2^d(L_*^2+m)).
 \tag{3}
$$

Consequently, when $m=0$ and $t$ is fixed, $\ell(s+d)=\Omega_{\alpha,t}(\min\{n^\alpha,n\,2^{-d/2}\})$. Indeed if $L_*>n^\alpha$ the first alternative already holds for large $n$ and positive $\alpha$. Otherwise apply (3) and absorb the fixed $t$. For example, $d=\lfloor\log n\rfloor$ still forces $2^{\Omega(\sqrt n)}$ total size. In particular this applies to unrestricted-depth circuits over binary AND, binary OR and unary NOT.

**Figure 1.** With $m=0$ and fixed $t$, take $d=\gamma\log N+O(1)$ and $s+d=2^{n^{\beta+o(1)}}$. Equation (3) excludes the strict region below $\beta=\min\{2/3,1-\gamma\}$ for $0\le\gamma\le1$. The boundary is a lower bound. No matching circuit construction is asserted.

**Theorem 4 (small cliques).** Suppose $K/\log n\to\infty$ and $K\le n/2$. For $s+d\le n^A$, $2\le t\le C\log n$ and $m=0$,

$$
 d\ \ge\ \log N -2\log\log N-O_{A,C}(1).
 \tag{4}
$$

This holds for adaptive branches and hence also for inverters. There is a stronger finite statement with special wires in Section 13. Taking $K=(\log n)^{1+\epsilon}$, rounded up for any fixed $\epsilon>0$, illustrates why shrinking the certificate matters.

**Theorem 5 (two limits).** Within the class of tests in Section 3 a literal projection into graph clique forces $2^{30}k^3\le n^2$, and even a shared fan-in-$k$ monotone real circuit of size at most $2^{2k}$ computing all edge predicates forces $k^3\le 2\ell(k)n^2$ for $k\ge64$. At test price $2^{61}k^2$ the maximum guaranteed depth of an adaptive tree of literal tests is $\Theta(N/k^2)$ in the range of Section 13 with $K\le n/2$. The supremum of expected step counts over finite randomized strategies has the same order under the sampling law of Section 14.

## 2. Relation to earlier bounds

A direct DNF for half-clique has size $2^{O(n)}$. Reaching this exponent from below would close a real gap even just for binary monotone Boolean circuits. A different goal is to determine what can be proved by embedding a particular kind of hard test. These questions have different answers here.

The approximation method begins with Razborov and Alon–Boppana. Błasiok and Meierhöfer [BM] obtain a square-root-scale exponent in the number of vertices via random-graph rejection and planted-clique acceptance. De Rezende and Vinyals [RV] obtain $n^{\Omega(K)}$ up to $K\le n^{1/2-\epsilon}$ via lifting. Their parameter ranges and promise results matter. Equation (1) improves the power in the exponent for exact half-clique relative to these bounds. It does not in general give their dependence on small $K$, or prove their approximation results. The reduction here produces special graphs, with no requirement that they resemble random graphs.

### The ingredients behind the proof

Sheshadri [S, v2] gives a comparison of two monotone DNFs under bounded independence, a square-root exponent in the number of inputs of a binary span test, a distributional negation argument and a dense packing into half-clique. The Boolean comparison and the strategy of charging a transcript on successive disjoint copies are central inputs to this work. We give proofs, including formal proofs, and use the same general strategy for the induced matchings. The dense matching construction in Section 12 adapts the geometry of Alon, Moitra and Sudakov [AMS].

Nistal [Ni, Theorem 2] treats real gates, randomization and wide fan-in for binary span, with exponent proportional to $\min\{\sqrt u,u/t\}$ on $u$ inputs. We follow his use of dyadic rectangles for comparing scores, closure applied twice and the maximum over a common small support for all the inputs to one gate [Ni, Sections 5.3–5.4 and equation (22)]. Our presentation implements the score selection via capacities and counts the subcollections of failing samples by a two-way recurrence. In particular, a square-root exponent for a span problem, including at wide fan-in, is prior work. The steps here that change the bound for *clique* are choosing one enabled symbol per row with a short joint certificate, paying only $\delta$ times the $\delta$th root of the alphabet size in vertices per row, and controlling all the queries to arbitrary Boolean gates together.

For negations, Kardeş [K, Theorem 1.2] proves a lower bound near $\log n$ for half-clique and studies other thresholds and families. Cruz [C] gives a deterministic reduction on an OR of independent copies. **Sheshadri already proves (4) for Boolean half-clique**, including randomization and both roundings, and reports a Lean verification. His proof of Lemma 18 also permits padding to smaller thresholds once they exceed its control and data count. With $\ell$ input flags, that count is $2\ell+p+2M+1$, where $p$ is the number of local constraints and $M\le(2\ell)^{16}$. For the span tests with $\ell$ of order $(\log n)^2$ it is already polylogarithmic in $n$. Section 13 brings the required count down to order $\log n$ for each fixed polynomial budget. Sections 10–13 retain the leading and second terms with real gates, pathwise adaptive computation and much smaller clique thresholds. The separate tradeoff (3) reaches sizes far above polynomial. It also allows special wires, which can be spent differently in each branch.

There are several ways to mix gate types. Jukna [J] allows real gates of bounded arity together with Boolean gates restricted by the lengths of minterms or maxterms. Sheshadri [LS, Theorem 1.4] treats a cost model including linear programs and monotone span programs and proves an exponential lower bound for half-clique. Here a special gate may compute any monotone Boolean function, and its incoming wires are charged. The size of a description of that function is irrelevant. Krajíček and Oliveira [KO] study local oracles with a locality parameter on pairs of positive and negative inputs. A fan-in bound on extra gates in this paper does not assert a locality bound in that model.

### Why the last term matters

Fischer's simulation [F] can reduce the number of negations of an existing circuit on $N$ inputs to $\lceil\log(N+1)\rceil$ at polynomial overhead. It gives no polynomial-size construction for clique without a small starting circuit. More strongly, by Kardeş [K, Theorem 5.2], a monotone family in $\mathrm{P/poly}$ can save any fixed number of negations from $\lceil\log N\rceil$ with polynomial size, for all sufficiently large $N$. This applies to half-clique by extending it trivially at nontriangular lengths.

Consequently, a lower bound $\log N-O(1)$ with **one fixed additive loss excluding all polynomial sizes** for Boolean half-clique would give $\mathrm{NP}\not\subseteq\mathrm{P/poly}$. Dependence of that loss on the polynomial degree would need separate analysis. Equation (4) leaves a growing loss even at each fixed degree. Section 14 explains why increasing the number of tests of the present kind cannot remove it.

Throughout, the numbered references identify comparisons and mathematical antecedents. None is an unproved hypothesis of a Lean lower bound. This is a research preprint. No priority claim is intended.

## 3. The test and the product estimate

Identify a bit vector with its support in a finite set $V$. A term $S$ is present in $z$ if $S\subseteq z$. A family of terms is a monotone DNF and its width is the largest term size. The empty family is false and the empty term is true. Every probability below is a finite average. Samples are allowed to have repeated outcomes.

**Definition.** A test $(X,Y;R,k)$ has integer $k\ge2$, $R\ge 2^{36}k$ and the following laws.

1. $X$, the negative sample, has unbiased bits independent in every set of size at most $256k$.
2. $Y$, the positive sample, satisfies
$$
  \Pr[S\subseteq Y]\le 3(2^{24}R)^{-|S|}
  \qquad (|S|\le 2k).
  \tag{5}
$$

The formal condition on $X$ is orthogonality of the sign products of order at most $128k$. These formulations agree, since a product of two sign products is the product on the symmetric difference, every nonempty set of size at most $256k$ is such a difference, and the sign expansion recovers each joint probability. The names of the samples prescribe which way a separator should point. They place no computational hypothesis on the separator.

**Test lemma.** If $2^{35}(k+t)\le R$, a single threshold output $f$ of a monotone real circuit of fan-in at most $t$ and size at most $2^k$ has
$$
 \Pr[f(Y)]-\Pr[f(X)]\le1/8.
 \tag{6}
$$
In particular no mixture of such circuits separates the two supports with worst-case error at most $1/3$. We will need a stronger, simultaneous form of the proof.

### Product sampling

A nonempty list of sets $W_i$, with repetitions counted, is $D$-spread if the fraction containing any given $S$ is at most $D^{-|S|}$. A **wash** is a product set containing each point independently with probability $2^{-20}$. If the sets have size at most $w\ge1$ and $D\ge2^{35}w$, the probability a wash contains no $W_i$ is at most $2^{-648w}$.

Here are details of a fragment argument, in the spirit of [S] and [PP]. For $M$ original labels, allow a changing family of current width $u$ with at least $(1-2^{-u-1})M$ active labels and at most $M/D^{|S|}$ occurrences containing any $S$. For a mask $Z$ of independent density $1/b$ with $32b\le D$, retain a label if some subset of its witness of size strictly less than $u$ completes $Z$ to contain some active witness. Use that subset as its next witness.

When $u>0$, a lost label has size $u$ and $Z\cup W_i$ contains only the witness $W_i$, up to repetitions. Indeed, if a different witness were there, its intersection with $W_i$ would give a smaller completion. Forcing $W_i$ into the mask multiplies the probability estimate by at most $b^u$, by counting preimages of uniform $b$-ary words. For any forced word, the number of labels of a unique witness of size $u$ is at most $M/D^u$. The expected loss is at most $M/32^u$. With probability at least $3/4$ we lose at most $2^{-u-1}M$ labels. In that case the invariant holds at width $u-1$ and a hit later suffices after adjoining $Z$. Otherwise retain the previous family.

Induction on the number $a$ of masks gives failure at most $4^u 2^{-a}$. At $u=0$ an active empty term remains. At positive width use the contributions $1/4$ for a failed step and at most $1/4$ from reducing the width. With $a=650w$ and $b=2^{30}w$, the union has independent coordinates and marginal at most $a/b\le2^{-20}$. This proves the assertion by monotonicity.

### From one core to many

Say a set $C$ supports a family $F$ at spread $D$ and width $w$ if there is a nonempty $D$-spread list of sets of size at most $w$ each of which, when added to $C$, contains a term of $F$. Assume $w\ge1$ and $D\ge2^{35}w$. For independent washes $Z_1,Z_2$ put $Z=Z_1\cup Z_2$. Suppose every term of $G$ has size at most $w$ and supports $F$ in this sense. Then
$$
  \Pr[G(Z)\land\neg F(Z)]\le 2^w\,2^{-648w}.
  \tag{7}
$$

Conditionally on the union, a specified present term lies in $Z_1$ with probability at least $2^{-w}$ by independent coordinate swaps. Choose it from the union first to pay that factor. In the resulting upper bound the event requires $G(Z_1)$ and failure of $F(Z)$. Now choose a term from $Z_1$ alone. The independent second wash hits its completions except with the probability just proved. This order of choices avoids a factor equal to the number of terms.

## 4. A comparison for real scores

Call a monotone real function $w$-local if every input $z$ contains a set $C$ of size at most $w$ with $f(C)=f(z)$. Such a function is the maximum of the scores on its contained small sets. All its upper level sets are width-$w$ DNFs. We need a comparison uniform over the levels, because gate values have no precision bound.

**Comparison lemma.** Suppose $w\ge1$, the sign products of $X$ through degree $64w$ are orthogonal, and $f,g$ are $w$-local. Suppose $g$ takes fewer than $2^b$ distinct values with $b+1\le 2^{100w}$. With $Z$ as in (7),
$$
 \Pr[f(Z)<g(Z)]\le2^{-600w}
 \quad\Longrightarrow\quad
 \Pr[f(X)<g(X)]\le2^{-20w}.
 \tag{8}
$$

The proof uses a comparison kernel as in [S, Section 3] and the division by ordered scores from [Ni, Section 5.3]. To see why joint control of the scores is possible, consider an input $x$ with $f(x)<g(x)$ and a product point $z$ with $f(z)\ge g(z)$. Choose $C(x)$ attaining $g(x)$ and $W(z)$ attaining $f(z)$. If $g(z)<g(x)$, then $C(x)$ is missing from $z$. Otherwise $W(z)$ is missing from $x$. Splitting the ordered score ranks into halves repeatedly makes each of these alternatives uniform on rectangles.

### The correlation bound

Write $m=64w$, $a=2^9$, $\theta=1-(1-2^{-20})^2$ and $c=(1-\theta)/\theta$. Write $\xi_i$ for the sign of input bit $i$, with plus on presence. On $Z$ use $\eta_i=a$ on presence and $-a/c$ otherwise. The $\eta_i$ have mean zero and second moment $a^2/c\le1$. Subscripts that are sets denote products. On either side the functions indexed by $|S|\le m$ are orthogonal with squared norms at most one.

For such a system $\chi_S$ and $|C(x)|\le w$, suppose $|b_S(T)|\le H$. Then
$$
 \sum_{|S|\le m}
   \big(\mathbb E h(x)\chi_S(x)b_S(S\cap C(x))\big)^2
       \le 2^{4m}H^2\mathbb E h^2.
 \tag{9}
$$
Expand $b_S$ by inclusion-exclusion into indicators $1_{T\subseteq C(x)}$ for $T\subseteq S$. Coefficients have absolute value at most $2^m H$. Cauchy–Schwarz on at most $2^m$ terms costs another $2^m$ after squaring. Reverse the two sums and apply Bessel's inequality at each fixed $T$ to $h\,1_{T\subseteq C}$. Each $x$ is counted at most $2^w\le2^m$ times. This proves (9).

Use independent $X,Z$ and the kernel
$$
 \mathcal K(x,z)=\sum_{|S|\le m}a^{-|S|}\xi_S(x)\eta_S(z)c^{|S\cap C(x)|}.
 \tag{10}
$$

Its conditional mean over $Z$ is one. By (9) on both sides and Cauchy–Schwarz, on a rectangle $P\times Q$ the absolute integral is at most
$2^{276w}\sqrt{\Pr(P)\Pr(Q)}$. The exponent uses $c\le2^{20}$. The same estimate holds with extra factors bounded by one, depending separately on $S\cap C(x)$ and $S\cap W(z)$ for each $S$. Restricting to $|S|>63w$ improves the constant to $2^{-291w}$ by $a^{-63w}$.

### Cancellation on each rectangle

On $P=\{f(X)<g(X)\}$ integrate first against all $Z$. The part with $f(Z)<g(Z)$ contributes at most $2^{-24w}$. For the rest, split the rank square by the first differing binary digit, including a last level for equality. This takes $b+1$ levels. At each level the rectangles have disjoint row projections and disjoint column projections, since the two off-diagonal rectangles of a pair use opposite halves.

On a rectangle with $g(z)<g(x)$ choose a missing element of $C(x)$ in $z$. Toggling it in $S$ cancels all summands with $|S\setminus C(x)|\le63w$ pointwise. Its multiplier on insertion is $a^{-1}\cdot 1\cdot(-a/c)c=-1$. The cutoff $m=63w+w$ permits the toggle. In the other order choose a missing element of $W(z)$ in $x$. It lies outside $C(x)$ and its multiplier is $a^{-1}(-1)a=-1$. The analogous cancellation holds for $|S\setminus W(z)|\le63w$.

Each residual sum thus has the extra factor allowed after (10), supported on $|S|>63w$. Summing the rectangle bounds costs at most $2\cdot2^{-291w}$ at each level, by the sum of their marginal probabilities. This proves (8). The Boolean case requires no condition on a score count. The proof also gives the following useful form. If a rectangle of events has short witnesses on both sides with one of the two missing-witness conditions throughout, its kernel integral has the tail bound just proved.

### Reducing the number of scores

Put $D=2^{35}k$. For a $k$-local $f$, give every set $T$ of size at most $k$ score $f(T)$. Consider multisets of these terms satisfying the capacity
$$
 \#\{\text{selected copies containing }S\}\le D^{k-|S|}\qquad(|S|\le k).
$$

Maximize the sum of $(D^k+1)^{\mathrm{rank}(f(T))}$ over the selected copies, ranking distinct scores from lowest to highest. Each $T$ contains an $S$ already at capacity among terms of score at least $f(T)$, since otherwise $T$ could be added to that prefix. Discarding the lower scores costs less than the new copy is worth, since there are at most $D^k$ copies in total. Call every saturated $S$ a core. Score it by the minimum selected score above it. The maximum core score $j(z)$ on $z$ is everywhere at least $f(z)$, is $k$-local and has at most $D^k$ values. The empty set is a core. For each core, the extensions left by its selected copies form a $D$-spread list, by dividing the capacity at $S\cup U$ by that at $S$ for sets $U$ disjoint from $S$.

The swap proof of (7) applies to the event $f(Z)<j(Z)$. Choose a maximizing core from the union. If it lies in the first wash, the best core of that wash has the same score. A hit among its extensions by the second wash contradicts the event. Equation (8) now shows $\Pr[f(X)<j(X)]\le2^{-20k}$, since $b=(D+1)k$ suffices.

For any $k$-local $g$, define $\sigma_g(S)$ to be the highest score $g(T)$, $|T|\le k$, for which $S$ supports the width-$k$ family at or above that score, with spread $D$ and completions of width at most $k$. The bottom score is feasible. Define $g^+(z)=\max_{S\subseteq z,\,|S|\le k}\sigma_g(S)$. This never decreases $g$. The values of $j^+$ are values of $j$. Applying the same swap and comparison with $j$ and $j^+$ gives
$$
 \Pr[f(X)<j(X)]\le2^{-20k},\qquad
 \Pr[j(X)<j^+(X)]\le2^{-20k}.
 \tag{11}
$$
The number of initial scores of $f$ has disappeared from the estimate.

## 5. Witnesses for all inputs of a gate

Suppose $g_1,\ldots,g_t$ are $k$-local. Except on a set of $Y$-probability at most $2^{-4k}$ there is one $U\subseteq Y$, $|U|<k$, such that
$$
             g_i(Y)\le\sigma_{g_i}(U)\quad(1\le i\le t).
             \tag{12}
$$
Here $R\ge2^{35}(k+t)$. The point of (12) is that one common set works for an arbitrary nondecreasing function of these signals.

**Proof.** Retain a collection $B$ of bad sample indices, with all samples containing the same $U$, and a set $J$ of requirements still to be met. Initially $U$ is empty. Split on the first remaining requirement. On the part where it is met, delete the requirement. It stays met when $U$ grows. On the other part, take for each sample an attaining set of the failed signal and remove $U$ from it. These residual sets cannot be $D$-spread. Otherwise the smallest attained score on this part would already be supported at $U$. Hence some nonempty set $S$, disjoint from $U$ and of size at most $k$, is present in more than a $D^{-|S|}$ fraction of this part. Keep that subcollection and enlarge $U$ by $S$, charging a factor $D^{|S|}$. The remaining requirements are unchanged.

A branch either ends at a set of size between $k$ and $2k$, or has no samples. Meeting all requirements before reaching size $k$ would contradict badness. At a leaf of size $u$ the probability charged to the initial collection is at most $3D^u(2^{24}R)^{-u}\le 2^{-6k}(D/R)^k$. Here we use (5) for the entire sample law. For clarity, the number of contributing leaves from a state is bounded by
$\binom{\max(0,k-|U|)+|J|}{|J|}$, by Pascal's identity and the strict growth on the second branch. The growth charge telescopes along each branch. Consequently the total is at most
$$
 2^{-6k}(D/R)^k\binom{k+t}{k}\le 2^{-4k}
$$
by $\binom{k+t}k\le(4(k+t)/k)^k$. This argument also works for a signal of fan-in zero.

### The circuit invariant

At each signal $u_i$ maintain a $k$-local representative $g_i$. Outside common exceptional events on the respective samples,
$$
 u_i(Y)\le g_i(Y),\qquad
 g_i(X)\le u_i(X),\qquad g_i^+(X)\le u_i(X).
 \tag{13}
$$
Inputs and constants represent themselves. For a literal, a supporting set for score one must already contain that literal, since the spread is greater than one.

Following [Ni, equation (22)], for the next gate $h$ first take the $k$-local function
$$
 f(z)=\max_{\substack{S\subseteq z\\|S|\le k}}
       h\big((\sigma_{g_i}(S))_i\big).
$$
By (12) and monotonicity it dominates the correct value on $Y$ outside the old errors and one new error of probability at most $2^{-4k}$. On $X$ every argument is bounded by $g_i^+(X)$, so the gate dominates $f(X)$ outside the old errors. Use $j$ of (11) as the new representative. Its two new negative errors together cost at most $2^{-4k}$. Thus the exceptional sets for the entire circuit have probabilities at most $s2^{-4k}$ each. **All threshold cuts of all available signals** have short DNFs with these same exceptional sets. This uniformity is used twice below.

To finish (6), let $F$ be the width-$k$ DNF for the output cut. If $\Pr[F(Y)]<1/16$, add the positive exception. Otherwise choose a contained witness on each success. By (5) the conditional list is $R$-spread, since the factor $16\cdot3$ is absorbed for nonempty sets. Thus the empty term supports $F$. Equations (7) and (8) with width $2k$ show $\Pr[\neg F(X)]\le 2^{-40k}$. Adding the negative exception again suffices, since $s2^{-4k}\le1/64$. Averaging (6) over the coins proves the test lemma.

## 6. A transversal with a short description

The benefit of a transversal is that a witness must choose exactly one symbol from each row. A clique can record this without allocating a vertex to every flag. The construction needs two apparently conflicting properties. Choices must be sufficiently unconstrained that positive inputs are sparse in the sense of (5). Yet the collective constraint must exclude a highly independent negative distribution.

Let $k\ge2$ and let $q$ be a power of two at least $2^{60}k$. Use
$$
 T=2^{14}k,\qquad r=2^{10}k,\qquad m_0=2T,\qquad
 |F|=q^2,\qquad B=F^r.
$$
Here $F$ is a finite field and $B$ is an additive group. The flags are pairs in $I\times J$ with $|I|=T$, $|J|=q$. Assign distinct names $\alpha_e\in F$ to the $Tq$ flags. Use the columns
$$
 v_e=(1,\alpha_e,\ldots,\alpha_e^{m_0-1})^\top,\qquad
 A_e=H_d v_e,\qquad (H_d)_{ij}=d_{i+j}
$$
with zero-based indices and a word $d$ of length $m_0+r$. One last entry of the word is harmless. Given a target $b\in B$, the monotone predicate $P$ asks for a choice $u:I\to J$ of enabled flags with $\sum_i A_{i,u(i)}=b$.

**Lemma (choice of labels).** For $2^{36}k\le R\le q/2^{24}$, one can fix $d,b$ and obtain a test $(X,Y;R,k)$ on which every $Y$ satisfies $P$ and every $X$ fails $P$. In fact no subset of enabled flags of $X$ has label sum $b$.

**Proof.** The first $m_0$ powers give linear independence on every set of at most $m_0$ distinct names, by polynomial interpolation. In particular the uncompressed sums for two distinct subsets of size at most $T$ are different, also in characteristic two. For a fixed nonzero vector $v$, the map $d\mapsto H_d v$ is onto. In increasing row order, set the entry $d_{i+j}$ for the *last* nonzero coordinate $j$ of $v$. It has nonzero coefficient and changes no earlier row. Linear surjectivity means the output of a uniform word is uniform.

Take independent uniform $d,b$. Two applications of the union bound suffice.

* For every pair $S,U$ of size at most $128k$ each, exclude equality of the two compressed sums for distinct sets, and exclude difference $b$ even when $S=U$. Each alternative costs at most $1/|B|$. There are at most $(Tq+1)^{256k}$ pairs by padding. The failure probability is at most $1/4$ because $8(Tq+1)^{256k}\le |B|$.
* Fix at most $2k$ prescribed flags $S$. For consistent prescriptions, the number of extensions satisfying the target has mean $\mu_S=q^{T-|S|}/|B|$ and variance at most $\mu_S$. Indeed the uncompressed sums of different extensions are distinct, so equality after compression costs $1/|B|$ and hitting the independent target costs that factor again. Chebyshev's inequality gives probability at most $4/\mu_S$ of a deviation exceeding half the mean. The total failure probability is at most $1/4$, since
$$
       16(Tq+1)^{2k}|B|q^{2k}\le q^T .
$$
Inconsistent prescriptions have zero extensions. Both numerical bounds follow from $Tq+1\le q^2$ and the chosen $T,r$.

Fix an outcome passing both tests. The second property includes the empty prescription, so solutions exist. Let $Y$ consist of exactly the flags of a uniform solution. Dividing the upper count for $S$ by the lower count for the empty prescription bounds its presence probability by $3q^{-|S|}$.

For the negative sample take a uniform binary linear functional on $B$ conditioned to take value one on $b$, which is nonzero by the first property. Enable exactly the flags it sends to zero. No enabled subset can sum to $b$. The sign product on any nonempty set of at most $256k$ flags has expectation zero. Split the set in two halves. The sum, which in characteristic two is also a difference, is neither zero nor $b$. Its value under the conditioned functional is fair. Equivalently, translate the space of functionals by one vanishing on $b$ and taking value one on that sum. This proves the test conditions.

The construction is existential. Selecting good fixed constants does not require a search in a circuit being lower bounded. For a nonuniform lower bound it is enough to exhibit one projection on which the supposed circuit would violate (6).

## 7. Checking all the equations

A dense check of $H_d$ or a separate evaluation of the powers in every column could cost more than the vertices saved by packing the alphabet. We describe a Boolean verifier of near-linear cost in $T$. The verifier may negate bits. Its gates are converted to fixed compatibility constraints inside the projection, and are never used as gates of the circuit subject to the lower bound.

Write $m_0=2T$ and $w=\log |F|$. Besides a symbol in each row, guess a word $v\in F^{m_0}$. Let $V(z)=\sum_{i<m_0}v_i z^i$ and let $\lambda_i$ be the name of the chosen flag in row $i$. We need to verify two identities,
$$
 V(z)\equiv\sum_i\frac{1}{1-\lambda_i z}\pmod{z^{m_0}},
 \qquad H_d v=b.
 \tag{14}
$$
The first sum is a formal power series. A balanced tree builds its numerator $p$ and denominator $q_0$ by replacing two fractions $p_1/q_1,p_2/q_2$ by $(p_1q_2+p_2q_1)/(q_1q_2)$. A missing leaf contributes $0/1$. The denominator has constant coefficient one, so comparing the first $m_0$ coefficients of $q_0 V$ with $p$ enforces exactly the first identity. For the second, compare coefficient $m_0+r-1-i$ of
$$
       V(z)\sum_{j<m_0+r} d_j z^{m_0+r-1-j}
$$
with $b_i$, for $0\le i<r$. Thus two additional polynomial products suffice. Existence of the auxiliary word follows by taking the true moments.

### Multiplication in characteristic two

Here are the details of the additive transform used for the gate count. Start at $P_0(z)=z$. At level $i$ choose $a$ with $c=P_i(a)\ne0$ and set
$$
  P_{i+1}=P_i^2+cP_i.
$$
Such an $a$ exists when $2^i<|F|$ by the root bound. Each $P_i$ is monic and additive and consists only of powers of degree $2^j$. A translate $P_{i+1}(z+b)$ at level $i+1$ factors into two translates at level $i$ differing by a nonzero constant $c$. In particular the factors are coprime.

To multiply modulo a translate at level $i+1$, put $u=2^i$. Each child modulus is $M=z^u+L$, where $\deg L\le u/2$ and at most $i+1$ coefficients of $L$ are needed. For each input of degree below $2u$, replace its high half $z^u b$ by $-Lb$. The resulting length is at most $u+\lfloor u/2\rfloor$. Fold once more to get length at most $u$. For $u=1$ a single fold already suffices. Compute the two smaller modular products. Given residues $p_0,p_1$ at $M,M+c$, respectively, the result is
$$
          p_0+M(p_0-p_1)/c .
$$
It has degree below $2u$ and the required residues. All divisions are by fixed field constants. Multiplication by the sparse tail, including its shift, costs $O(u(i+1))$ field operations for the whole word.

For an explicit accounting write $A(h)=32\cdot 2^h(h+1)^2$. Modular products at level $h$ cost at most $A(h)$. For the induction at $h=i+1$ each child uses at most $2(3u)(2i+4)+A(i)$ operations including both reductions. Reconstruction costs at most $3u+2u(2i+4)$ more, which fits the claimed recurrence. At level zero multiply constants. If both original lengths are at most $2^{h-1}$, the result at level $h$ is the ordinary product by its degree bound. This is the only transform estimate needed here.

### Total cost

Let $2^h$ bound the number of names and suppose $m_0+r\le2^{h+2}$ and $2^{h+3}\le |F|$. The balanced tree costs at most $128\cdot 2^h(h+3)^3$ field operations. A join above two height-$i$ trees uses three products at cost $A(i+2)$ each and at most $2^{i+1}+1$ additions. This gives the estimate by induction.

In an arbitrary binary basis each coordinate of a product is a binary bilinear form. Schoolbook multiplication and XORs give the safe bound $G(w)=w(4+5w^2)$ Boolean gates per field operation. With guesses supplied as bits, the following number of binary Boolean gates and inverters suffices for checking (14).
$$
 \begin{aligned}
 Q(h,m_0,r,w)={}&(128\cdot 2^h(h+3)^3+2A(h+3))G(w)\\
                 &+(m_0+r)(6w+1)+1 .
 \end{aligned}
 \tag{15}
$$
The second line compares words with the guesses and the fixed target. These estimates apply equally when some of the names are identically zero. They count the gates of one circuit with shared intermediate signals.

## 8. Splitting a flag into vertices

Let $q=2^{\delta l}$. Write a symbol as $\delta$ independent chunks of $l$ bits each. Use a binary basis of $F$ so that the first $\delta l$ bits of a name are the row index, encoded injectively, and the last $\delta l$ bits are the chosen symbol. Thus the name bits are constants or readings of single chunks.

A **panel** consists of slots, possible tiles in each slot and a set of legal displays choosing one tile per slot. We require that pairwise realizability of tiles, including each tile with itself, implies joint realizability. A display of independently chosen chunks and auxiliary bits has this property. It is preserved on adding a gate. Give it a slot with at most four tiles, each specifying the incoming bit or bits. The gate output is determined by that tile. Pairwise agreement with earlier slots that determine the inputs forces the correct tile. Induction proves the assertion. A condition read at one slot, such as acceptance at the output, can then be imposed by allowing only pairs occurring on displays satisfying it.

Start with the $T\delta$ chunk slots and $2Tw$ binary slots for $v$. Add the verifier of Section 7. Each tile is one vertex. For a $\delta$-set of vertices with distinct slots, require every pair to occur on some accepting display. If the set consists of the $\delta$ chunk tiles of one row, also require its availability bit. All other edges use only constants. Repeated slots are forbidden. Thus every edge input is a constant or one original flag.

A clique with as many vertices as slots uses each slot once. Every pair in it extends to a $\delta$-subset of it, so all pair constraints hold. The panel property gives a single accepting display and each required flag is enabled. Conversely every feasible transversal extends to such a clique. This also explains the need for at least $\delta$ slots. To raise the target size to $K$, add the difference in universal vertices and isolate unused vertices. In a $K$-clique at least the original slot count must still come from the panel.

**Figure 2.** On the left a single graph edge reads a flag for two chunks. One choice is highlighted. On the right a matching lets three rows share positions with other tests. Dotted cross pairs cannot request flags of another test. Section 12 proves this requirement and explains the constant constraints.

### Choosing a scale

Apply Section 6 with $k=2^j$ and $T=2^{14}2^j$, so $h=j+14$, $w=2\delta l$, and write $Q$ for (15). The respective slot and vertex bounds before padding are
$$
    U=T\delta+2Tw+Q,\qquad V=T\delta\,2^l+4Tw+4Q.
$$
For $j+60\le\delta l$, substitution in (15) gives
$$
 U\le 2^{32}2^j(\delta l)^6,\qquad V\le T\delta\,2^l+4U.
 \tag{16}
$$
For example, use $h+4\le\delta l$, $2^h=2^{14}2^j$ and bound all lower powers by the sixth power. It suffices that $U\le K$ and $V\le n-K$. These conditions leave room even after the universal vertices are counted.

Set $L=\ell(s)$, $M=\max(L,t)$, $j=\ell(L)$ and choose $l$ with
$$
        \ell(M)+60\le\delta l\le\ell(M)+60+\delta.
$$
Then $L<2^j\le2L$ and $q\ge 2^{60}\max\{2^j,t\}$. Use $R=2^{36}\max\{2^j,t\}$ so that $2^{35}(2^j+t)\le R$. A successful projection would give a circuit of size $s<2^{2^j}$ separating the test, contradicting (6). This projection costs no gates, including for each fixed coin.

By (16), $8U\le 2^{36}L(\lfloor\log M\rfloor+61+\delta)^6$, and
$$
     (2T\delta\,2^l)^\delta\le (2^{17}L\delta)^\delta\,2^{61}M.
$$
If both strict alternatives of Theorem 1 failed, $K$ and $n-K$ would each be at least $8U$, and $n-K$ would also be at least $2T\delta\,2^l$. This suffices for both room inequalities. Finally, with $z=\lfloor\lfloor\log M\rfloor/\delta\rfloor$, use $\lfloor\log M\rfloor+61+\delta\le\delta(z+33)$, $(z+33)^6\le 33^6\,2^z$ by induction, and $2^{z\delta}\le M$. This absorbs the first alternative in (1). The second fits directly. This proves Theorem 1.

## 9. What a large Boolean gate can demand

Fix $k\ge2^{256}$, $w=\ell(k)$, $R=2^{60}k$ and use a test with parameters $(R,2k)$, called a window below. We use $s\le2^k$ and $t\le k$. First assume $2^{48}m\le k^2$ and no branches. For a deterministic computation with output $f$ we prove both
$$
 \begin{aligned}
 \Pr[f(Y)]\ge 1/32 &\ \Longrightarrow\ \Pr[f(X)]\ge 7/8,\\
 \Pr[f(X)]<2^{-8192} &\ \Longrightarrow\ \Pr[f(Y)]\le2^{-24w}.
 \end{aligned}
 \tag{17}
$$

Freeze the outputs of special gates of fan-in greater than $k$. There are at most $m/k\le k$ such gates, hence at most $2^k$ transcripts. For each transcript inline every smaller special gate as a real gate. In this computation of fan-in at most $k$, record all input comparisons to frozen gates and the output test. Section 5 gives a pool of at most $m+1$ width-$k$ DNFs for the record. Taking a union over the transcripts costs at most $2^ks2^{-4k}\le2^{-2k}$ error on either sample.

For each accepted positive sample $y$ outside these errors, take its true transcript. Let $H_y$ be the subcollection of the pool required by all comparisons true on this sample, including the output. All of $H_y$ hold on $y$. If they hold on a negative sample $x$ outside its errors, the computation accepts $x$. Indeed, the frozen true gates on $y$ must remain true in the actual run on $x$, by induction and monotonicity. A frozen zero changing to one can only help. Thus it suffices to handle a different conjunction for each positive sample, with a shared small pool per transcript.

### Short completions

We give the product estimates used here in detail. A light mask has independent density $2^{-23}$. A list of sets of size less than $2^w$ at spread $2^{32}w$ is missed by a wash with probability at most $2^{-8w}$. At spread $2^{35}w$ the same holds for a light mask.

In Section 3 replace the width parameter by its bit length. At a step with sizes below $2^{u+1}$ seek sizes below $2^u$. Take a minimal fragment $S$ of the current witness that completes the random set to a hit. After forcing $S$ into the set, $S$ lies in the first active witness contained there, since otherwise it could be shortened by intersection. Hence for size at least $2^u$, charging preimages as before, there are at most $2^{2^{u+1}}$ subsets of this first witness to consider. At spread at least $256b$ the expected lost fraction of the original labels is at most $2^{2^{u+1}}256^{-2^u}=64^{-2^u}$. The chance of losing more than $2^{-u-2}$ is at most $1/4$. This gives the same induction on the bit length. Use $10w$ masks with $b=2^{24}w$ for washes or $2^{27}w$ for light masks.

Call $T$ sufficient for a DNF if after adjoining $T$ a wash succeeds with probability at least $1-2^{-8w}$. Call $y$ suitable if, except for probability $2^{-12}$ over a light mask $Z_0$, one can choose $W_y\subseteq y$ of size at most $k$ so that a fresh wash added to $Z_0\cup W_y$ satisfies all of $H_y$ with probability at least $1-2^{-12}$.

**Claim.** Every collection of accepted nonexceptional samples of mass at least $2^{-k}$ contains a suitable sample.

Keep a single transcript of mass at least $2^{-2k}$. For $|U|\le4k$ maximize $R^{|U|}|B|$, with $B$ the retained indices containing $U$. By (5), $24|U|\le 2k+2$, in particular $|U|\le k/2$. Within $B$, after deleting $U$, occurrence probabilities for sets of size at most $2k$ are bounded by $R^{-|S|}$ by maximality.

Strip $U$ from every term of a pool member $F$. Among any nonempty $A\subseteq B$ satisfying $F$, pick one stripped witness per member. For $D=2^{32}w$ maximize $D^{|T|}|J|$ over $T$ and the indices $J$ of chosen witnesses containing $T$. Residual witnesses on $J$ are $D$-spread, so $T$ is sufficient for the stripped DNF. Also
$$
 |A|\le D^{|T|}|J|,\qquad R^{|T|}|J|\le|B|,
 \qquad k^{|T|}|A|^2\le |B|^2,
 \tag{18}
$$
using $kD^2\le R^2$. Thus at most a $k^{-4}$ fraction of $B$ satisfy $F$ but contain no sufficient subset of size at most eight.

If the empty set is insufficient and $h$ singletons are sufficient, the fraction satisfying $F$ is at most $(h+1)/k$. Indeed, at most $h/R$ contain a sufficient singleton outside $U$. On the remaining indices (18) requires $|T|\ge2$. Therefore the mean cost over $B$ of a satisfied requirement with no sufficient empty set or singleton supplied by $Z_0$ is at most
$$
    \frac{h+1}k(1-2^{-23})^h\le 2^{23}/k,
$$
where such a requirement costs one unit. Add a penalty $k$ for each satisfied requirement lacking a sufficient subset of size at most eight in the sample. The total expected cost is at most $(m+1)2^{24}/k\le k/2^{16}$. Choose one sample with conditional expectation no larger. It has no penalty. Except with probability $2^{-12}$ at most $k/16$ requirements cost a unit. Take $U$ and up to eight elements for each of these. This fits within $k$ and the union bound for the final wash costs at most $k^2 2^{-8w}\le2^{-12}$. This proves the claim.

## 10. Passing many conjunctions at once

Suppose $\Pr[f(Y)]\ge2^{-e}$ with $e=5$ or $24w$. Let $M_Y$ be the number of positive sample indices. Discarding the positive errors costs at most half the mass. By the claim in Section 9 at least half the remaining accepted indices are suitable, since $e+2\le k$. A random light mask $Z_0$ supplies the sets $W_y$ promised there for at least half of these suitable indices with probability at least $1-2^{-11}$ by Markov's inequality. Fix such a mask. We have a list $A$ of mass at least $2^{-e-3}$ with $W_y\subseteq y$ and $|W_y|\le k$.

### Getting many witnesses with four light masks

For any subcollection of at least half of $A$, maximize $R^{|T|}|J|$ for a core $T$ and the indices $J$ whose $W_y$ contain it. As before, $24|T|\le e+6$ and the residuals $W_y\setminus T$ are $R$-spread. Moreover $|J|\ge2^{-k}M_Y$. Indeed $2^{e+4}R^{e+4}\le2^k$ by $e+5\le40w$ and $4096w^2\le k$.

For an independent light mask $Z_1$, sum $2^{23|S|}1_{S\subseteq Z_1}$ over these residuals $S$. The mean is $|J|$. The pair moment is $2^{23|S\cap S'|}$, whose average over $S'$ for fixed $S$ is at most
$$
   (1+2^{23}/R)^k\le1+2^{-20}
$$
by expanding over subsets of $S$ and using spread. Except for probability $2^{-18}$ the sum is at least half its mean. Thus $T\cup Z_1$ contains at least $2^{-25k}M_Y$ of the original $W_y$.

It follows that at least half the indices of $A$ have a subset $T_y\subseteq W_y$ with this last probability guarantee. Otherwise apply the construction just made to those without such a subset. Choose these subsets before drawing $Z_1$. With probability at least $1-2^{-12}$ at least half of them succeed. In the successful list the original mass is at least $2^{-e-5}$.

Maximize $D^{|S|}|J'|$ on this list of $T_y$, now with $D=2^{35}w$. Since $D\le R$, (5) gives $24|S|\le e+7$. In the first case $S$ is empty. In the second, $R^{|S|}|J'|\le M_Y$ for nonempty $S$, and $kD^2\le R^2$ gives $k^{|S|}\le 2^{2(e+5)}$, hence $|S|\le128$. Write $r=0,128$ respectively. A light mask $Z_2$ supplies $S$ with probability at least $2^{-23r}$. By Section 9 an independent light mask $Z_3$ hits a residual $T_y\setminus S$ with probability at least $1-2^{-12}$. These two masks therefore supply one successful $T_y$, which suffices for the many hits with $Z_1$.

The union of the four light masks is dominated by a wash. The property of providing at least $2^{-25k}M_Y$ indices for which a final wash succeeds with probability at least $1-2^{-12}$ is increasing. With probability at least $1-2^{-11}$ the final wash retains at least half of these indices. For $Z$ the union of two washes, let $E$ be the event that $Z$ satisfies at least $2^{-26k}M_Y$ of the conjunctions. Multiplication gives
$$
  \Pr(E)\ge(1-2^{-11})^2(1-2^{-12})^2\,2^{-23r}
  \ \ge\ \begin{cases}99/100&r=0,\\2^{-2950}&r=128.\end{cases}
  \tag{19}
$$

### Returning to the negative sample

Put $P=\{f(X)=1\}\cup\{\text{negative error}\}$. Use (10) at width $k$ with $C=\varnothing$, and write $D_P(z)=\mathbb E_X[1_P\mathcal K(X,z)]$. With this empty choice, Bessel on each side gives $\mathbb E_Z[1_Q D_P]\le\sqrt{\Pr(P)}$ for every event $Q$, since the multipliers have absolute value at most one. Also $D_P+D_{P^c}=1$ by orthogonality on $X$.

For a fixed $y$ take $Q$ where $H_y$ holds on $Z$ but $D_P(Z)<1-2^{-k}$. Every $X$ outside $P$ fails a member of $H_y$. Split $P^c$ by its first failed member. On each rectangle against $Q$ there is a witness of this member in $Z$ missing from every such $X$. The tail bound following (10) therefore gives
$$
  2^{-k}\Pr(Q)\le\mathbb E_Z[1_Q D_{P^c}]
          \le |H_y|2^{-291k}\le2^{-281k}.
$$
Averaging over $y$ gives probability at most $2^{-254k}$ of $E$ with $D_P<1-2^{-k}$. On the complementary density region the Bessel estimate bounds its probability by $\sqrt{\Pr(P)}+2^{-k}$. Thus $\Pr(E)\le\sqrt{\Pr(P)}+2^{1-k}$. Together with (19) and the negative error at most $2^{-2k}$ this proves (17). The use of rectangles here matters because the kernel is signed.

## 11. Charging a test along an increasing sequence

For a deterministic branch-free computation let $c(z)$ be the number of incoming special-gate comparisons true on $z$, with multiplicity. Put $\beta=2^{-8300}k^2$. For $m\le k^{16}$, still with $t\le k$ and $s\le2^k$, we claim
$$
  \beta\big(\Pr[f(Y)]-\Pr[f(X)]-1/6\big)
     \le\mathbb E c(X)-c(\varnothing).
  \tag{20}
$$

If the right side exceeds $\beta$ there is nothing to prove. Otherwise replace by one any comparison true at the empty input. Of the others keep only comparisons true with probability at least $2^{-8192}$ on $X$, replacing the rest by zero. The number kept is at most $2^{8192}\beta\le 2^{-48}k^2$. The resulting signals are pointwise smaller or equal. When a comparison is replaced by zero, the corresponding threshold in the **already pruned prefix** still has probability below $2^{-8192}$ on $X$. By (17) its probability on $Y$ is at most $2^{-24w}$. Thus the output agrees on $Y$ except for probability $m2^{-24w}\le1/32$ by induction on the replacements. The first line of (17) bounds the gap of the pruned circuit by $1/8$. Since $1/8+1/32<1/6$, (20) follows.

### Branches and rank cuts

Consider one deterministic adaptive computation of branch depth at most $d$. Order its transcripts lexicographically, with the low branch first, padding to $d$ bits. Let $r(z)$ be its integer rank, starting at zero. This rank is monotone because the first different decision on comparable inputs must move from low to high. For every $i<2^d$, the predicate
$$
   g_i(z)=[r(z)>i]\ \lor\ ([r(z)=i]\land f(z))
$$
is computable without branching using at most $s+d$ gates and $m$ special wires when $t\ge2$. Follow the path for $i$ and combine its output with the branch predicates on the way back. On a low turn take OR with the current predicate, on a high turn take AND. Each combination is one ordinary gate on two thresholded signals. Unused ranks at a leaf give constant cuts or the leaf output. This construction uses the resource bound on just one path per cut.

Let $c_i$ count the true comparisons in this cut computation. Put
$$
 C(z)=(m+\beta)r(z)+c_{r(z)}(z).
$$
It lies in $[0,2^d(m+\beta)]$. Fix a baseline $a$ and put $i=r(a)$. On all $z\supseteq a$, $g_i(z)\ge f(z)$, and
$$
 C(z)-C(a)\ \ge\ c_i(z)-c_i(a)+\beta(g_i(z)-f(z)).
 \tag{21}
$$
For equal rank this is equality. A rank jump covers at least $m+\beta$, which pays for every comparison and the possible output difference. Apply (20) to the cut after fixing the baseline, changing only unused input bits. Equation (21) on the negative sample and $g_i\ge f$ on the positive sample give (20) for the actual adaptive output with $C$ in place of $c$, provided $s+d\le2^k$. The cut may depend on both the baseline and the coins.

### Independent copies

Suppose the target is the OR of $B$ independent copies of a predicate accepting the positive support and rejecting the negative support and the empty set. Start with all blocks empty. On the next unused block, both accuracy guarantees still apply if every preceding block has been fixed to a negative sample. Average (20) over coins. The gap is at least $1/3$, so the average potential increases by at least $\beta/6$ for **some** negative sample in this block. Choose it and continue. The choices can depend on the distribution but are common to all coins. Telescoping and putting $C_0=6\cdot2^{8300}$ gives
$$
  \begin{aligned}
    Bk^2&\le C_0 m &&\text{without branches},\\
    Bk^2&\le C_0\,2^d(k^2+m)&&\text{with branches}.
  \end{aligned}
 \tag{22}
$$
In the first line use $c$ directly, bounded by $m$. The same proof works after a substitution of constants and input bits, since these preserve the gate computations. In the second line replacing each inverter by a branch preserves all per-path budgets.

## 12. Sharing the verifier among many copies

We need $Bk^2$ of order $n^2$. A separate vertex set per copy would lose a factor $B$. Instead we share vertices, giving each copy its own edges. This section treats large $k$ using one verifier for all the copies. Section 13 uses a different allocation for small $K$.

Use the test of Section 6 at parameter $2k$ with
$$
 k=2^{2j},\quad T=2^{15}k,\quad r=2^{11}k,\quad
 l=j+42,\quad A=2^l,\quad q=A^2.
$$
Thus $q=2^{24}R$ for $R=2^{60}k$ as required. Name bits have length $4l$. All copies use the same fixed labels and target.

### A dense collection of induced matchings

Take two copies of the grid $\{0,\ldots,Q-1\}^u$, of size $D=Q^u$, where $u\ge2Q^4$ and $T\,256^u\le D$. We construct $M$ edge-disjoint matchings of length $T$ with
$$
 D^2/4\le MT\le D^2.
 \tag{23}
$$
Each is induced in their union. In particular, if both endpoints of a used pair belong to another matching, that matching must be the same one.

Keep pairs whose squared distance is within $u$ of its mean. At least half survive since the variance is at most $u Q^4$ by independence of the coordinate pairs. Split by the vector $x+y$. Within a part choose $T$ pairs with left endpoints at pairwise squared distance greater than $2u$. Their right endpoints are distinct as well. For two such pairs,
$$
   2\|x-y'\|^2+2\|x-x'\|^2=\|x-y\|^2+\|x'-y'\|^2.
$$
The cross pair is below the permitted distance interval. This proves inducedness. A ball of squared radius $2u$ has size at most $16^u$ since the sum of $2^{-\|x-z\|^2}$ over $z$ is at most $4^u$ by the geometric series on each axis. Thus greedy selection can continue whenever a part still has more than $T16^u$ pairs. Removing whole matchings leaves at most $(2Q)^u T16^u\le D^2/4$ pairs. This proves (23).

### The shared panel

Now specialize to $Q$ a power of two greater than one, so $D=2^h$ is even. Index the $B=Mg^2$ copies by a matching and a group in $[g]$ for each side. A flag of a copy is read by the edge joining the positions of a matched pair, with the corresponding groups and letters. By inducedness and disjointness this prescribes at most one flag for any pair. Use these slots.

* Two anchors record the matching and one group apiece.
* At each position on either side, a slot records an inactive symbol or the side's group and one letter in $[A]$.
* At every left position a mirror slot is inactive or records the letter of its right partner.
* Auxiliary bit slots record the $2T$ proposed moments.

A legal display before verification uses one copy. Precisely the matched positions are active, with the stated groups and consistent letters. Pairwise realizability forces a legal display. The anchors fix the matching and groups and force which positions and mirrors are active. For an active mirror and its partner, any display realizing both must use the same matching by inducedness. This forces the mirror's letter. The remaining choices are free.

Read the names at all $D$ left positions, using zero at inactive positions. The row part of a name is read at an anchor and the symbol parts at the position and its mirror, so every bit uses just one slot. Both $D$ and $T$ are even. The $D-T$ added zeroes thus contribute zero to every moment, including the constant one, in characteristic two. Use Section 7 with $2^h=D$, keeping $2T$ moments. Add verifier slots and restrict pairs to those realized on accepting displays, as in Section 8. A display requests exactly the flags of its own copy. A cross edge between different rows of a display cannot request any flag because the matching is induced. This proves the projection of the OR.

For the count let $b_0=2T(4l)$ and $Q_0$ be (15) with parameters $(h,2T,r,4l)$. Slots and vertices cost at most
$$
 \begin{aligned}
 U'&=2+3D+b_0+Q_0,\\
 V'&=2Mg+2D(gA+1)+D(A+1)+2b_0+4Q_0.
 \end{aligned}
$$
Assume $T\le D$, $h+4\le4l$, $l\ge132$ and $2D\le AT$. Then $2M\le DA$ by (23), and $U'\le2^{16}D(4l)^6\le DA$ by (15). For $n\ge16DA$, take $g=\lfloor n/(16DA)\rfloor$. Thus $16DgA\le n\le32DgA$. Both $U'\le\lfloor n/2\rfloor$ and $V'+\lfloor n/2\rfloor\le n$ follow. Squaring the last upper bound on $n$ and using (23) gives
$$
             n^2\le 2^{111}Bk^2.
 \tag{24}
$$

### Proof of Theorems 2 and 3

For an integer $a\ge32$ let $p=2(a-8)$ and $v=3a-8$. Set
$$
 Q=2^a,\quad u=2b,\quad h=2ab,\quad j=(a-8)b-8,\quad
 b_{\max}=\left\lfloor\frac{\lfloor\log n\rfloor-38}{v}\right\rfloor.
$$
Use any $2^{4a}\le b\le b_{\max}$. Then $T256^u\le D$ since $2j+15+8u=h-1$, and $2D\le AT$ since $h+1\le3j+57$. The other requirements above follow from $h+j+46=vb+38$ and $a\ge32$. Write $k_b=2^{pb-16}$.

With $s'=s$ without branches or $s'=s+d$ with them, either $\max(\lfloor\log s'\rfloor,t)\ge k_{b_{\max}}$, whence
$$
 n^p\le 2^{p(38+v)+16v}\max(\lfloor\log s'\rfloor,t)^v,
 \tag{25}
$$
or the largest scale accommodates both $\ell(s')$ and $t$. Use zero for the integer logarithm of zero. If $m\ge n^2$ the desired conclusions are immediate. Otherwise $m\le k_{b_{\max}}^{16}$ by the definition of $b_{\max}$. Using that scale in (22) and (24) gives (2) without branches.

With branches choose the **least** allowed $b$ for which $k_b\ge L_*$ and $k_b^{16}\ge m$. Let $H=\max(k_{2^{4a}},L_*)$. Then
$$
  k_b^2+m\le 2^{4a+1}(H^2+m).
$$
At the first scale this is immediate. Otherwise the preceding scale failed one inequality and its square was at most $L_*^2$ or at most $m$. Consecutive squares differ by a factor at most $2^{4a}$. Apply the second line of (22) and (24). Choosing $a$ fixed with $p/v>\alpha$ rules out (25) for all sufficiently large $n$ and absorbs the initial scale in the constant of (3).

## 13. Keeping the clique small

The $D$ slots per side of the shared panel can be prohibitive when $K$ is small. We now allow more vertices for the controls while keeping the number of slots linear in $k$. We use the same $k,T,l,A$ as in Section 12 and assume $j\ge2^{64}$. This very large cutoff makes the construction asymptotic.

### Coloring the positions

Set $Q=2^{16}$, $u=2j+16$ and $D=Q^u$. Use (23) with length $2T$. Here $u\ge2Q^4$ and $2T\,256^u\le D$. Give each grid position an independent uniform color from $16T$ possibilities. A row is clean if neither endpoint shares a color with another endpoint on the same side of its matching. Each row fails with probability at most $2(2T-1)/(16T)\le1/4$. Hence there exists a coloring for which at least half the matchings have at least $T$ clean rows, by comparing the total number of clean rows with $3T/2$ times the number of matchings. Keep $T$ clean rows of each such matching. Writing $M$ for the new number,
$$
              D^2\le16MT,\qquad M\le D^2.
$$
The colors are injective on the used positions on each side within each matching.

### A separate control panel per matching

Use the ordinary graph verifier of Section 8 on $T$ rows. Let $V$ denote its vertex bound from that section and put $L_0=2^{18}(2j+84)^6$. By (16) there are at most $TL_0$ slots. Bundle them into $T$ slots of length at most $L_0$, padding if necessary. A bundled tile records all the old tiles in that slot, so there are at most $T(V+1)^{L_0}$ vertices. Restrict to tiles occurring on displays. Pairwise realizability implies pairwise realizability for every two old slots, hence the panel property persists. Every requested letter is still readable from a single tile.

For each matching take a separate copy of these control vertices and $32T+1$ additional marker vertices labeled by the matching. Data vertices remain shared. They record a side, position, group and letter. An intended clique consists of a matching's controls on an accepting display, all its markers, and the $2T$ corresponding data vertices, with one common group per side. Permit pairs occurring together on any such choice before testing flag availability. On data pairs corresponding to a row impose the associated flag, uniquely determined as in Section 12.

The target size before padding is $T+32T+1+2T\le36T$. A clique using only data has size at most $32T$ since any two of the same side and color are incompatible. Thus a clique of the target size contains a vertex specifying the matching. All controls and markers must then belong to that matching, and all data positions must be among its endpoints. At most one vertex can be chosen per location, forcing every location to be filled. Pairwise compatibility recovers the display, and comparing each data vertex with its controlling slot recovers the letter. The groups agree on each side by compatibility. Conversely a feasible choice supplies all required edges, since inducedness prevents additional flag tests. This proves the projection.

### The finite bound

Define
$$
  R_j=16DA+2D^2\big(T(V+1)^{L_0}+32T+1\big).
$$
Suppose $36T\le K$ and $R_j\le n-K$. Put $g=\lfloor(n-K)/(16DA)\rfloor$. The control and marker vertices use at most half the surplus and the data vertices use $2DgA$. Hence there is room for padding. With $B=Mg^2$ we have
$$
  (n-K)^2\le 2^{113}Bk^2\le 2^{113}C_0\,2^d(k^2+m)
  \tag{26}
$$
for $s+d\le2^k$, $2\le t\le k$, $m\le k^{16}$. Indeed $n-K\le32DgA$, and (22) applies.

For the hypotheses of Theorem 4 take $k$ to be the smallest power of four at least $\max\{\ell(s+d),t,\lceil\log n\rceil\}$. Then $k=\Theta_{A,C}(\log n)$, where $A,C$ now denote the size and fan-in constants in that theorem. Thus $j$ eventually exceeds the fixed cutoff and $36T\le K$. By (16), $\log(V+1)=O(j)$, so $\log R_j=O(j^7)=o(\log n)$ and the surplus suffices. Taking logarithms in (26) with $m=0$ proves (4). In fact, for any fixed $A,C$, it suffices here to assume
$$
 K\ge 2^{23}\max\{\ell(s+d),t,\lceil\log n\rceil\},\qquad K\le n/2.
$$
Indeed $k$ is at most four times this maximum, and $36\cdot 2^{15}\cdot4<2^{23}$. The growing ratio in Theorem 4 allows one threshold sequence to work for all fixed polynomial degrees.

## 14. How far these tests can go

We prove Theorem 5. The first limitation concerns the strength of one test. The second concerns how many tests we can fit. Both allow arbitrary choices of the sample spaces subject to Section 3.

### One projection

Suppose each $\delta$-edge is assigned a constant or one test input, and every positive outcome gives a $K$-clique while no negative outcome does. In each witnessing clique at least $k$ distinct variables must occur. Otherwise some negative outcome contains all of them by independence. Choose $k$ such variables and one edge for each. The union of the endpoints has size at most $\delta k$. Completeness of this vertex set forces the $k$ variables. For each fixed vertex set revealing that many variables, (5) bounds the probability of completeness by $R^{-k}$. Therefore
$$
 R^k\le\sum_{i\le\delta k}\binom ni\le\binom{n+\delta k}{\delta k},
 \qquad
 (\delta k)^\delta R\le\big(4(n+\delta k)\big)^\delta.
 \tag{27}
$$
The second inequality in the count pads subsets to a common size using new points. The last bound uses $\binom ab\le(4a/b)^b$. In graphs $R\ge2^{36}k$ now gives $2^{30}k^3\le n^2$. For fixed uniformity (27) matches the power achieved in Section 8 when $R$ is proportional to $k$.

### What if the edges use a shared circuit?

Suppose instead that all edge predicates of a graph are threshold readings of one monotone real circuit with fan-in at most $k$, size at most $2^{2k}$, and $k\ge64$. The claim $k^3\le2\ell(k)n^2$ is immediate if $n>k^2$. Otherwise put $w=2\ell(k)$, so $4w\le k$ and there are at most $2^{2w}$ edge predicates. Section 5 gives width-$k$ DNFs for all of them, with common errors of at most $2^{-2k}$ on each sample by (13). Keep at least half the positive indices outside the error. Fix a witnessing clique $H_y$ per retained index.

Given $|U|<k$, condition on $U\subseteq X$. Call an edge difficult if its DNF fails with conditional probability greater than $2^{-3w}$. Inside any $H_y$ some edge must be difficult. Otherwise by a union bound the conditional probability of any failure is at most $2^{-w}$, while the negative error now costs at most $2^{|U|-2k}$. Some negative sample would have the whole clique.

Write $D=2^{32}w$. For any collection of retained indices whose cliques contain a particular difficult edge, take a present DNF witness for that edge on each sample and remove $U$. This list cannot be $D$-spread. Indeed Section 9 would give miss probability at most $2^{-8w}$ under two washes. Conditional on $U\subseteq X$, the remaining bits still have independent unbiased marginals jointly through order $128k$. The comparison with $C=\varnothing$ used in Section 10 bounds the conditional miss probability by
$$
     2^{-4w}+2^{-291k}\le 2^{-3w}.
$$
Here the rectangle where both sides miss uses Bessel and the remaining rectangle uses cancellation against a present witness. Containing a residual suffices for the original edge on the conditioned input, contradicting difficulty.

Start with all retained indices and $U=\varnothing$. Split the collection by the first difficult edge in the chosen clique, in a fixed edge order. In each nonempty part, failure of spread supplies a nonempty set $S$ of size at most $k$, disjoint from $U$, contained in more than a $D^{-|S|}$ fraction of the samples. Fix one such $S$ per part. Keep these indices and add $S$ to $U$. Stop at $k\le|U|\le2k$.

Each leaf is determined by the union of the endpoints of the chosen edges, at most $2k$ vertices. Indeed this union is contained in the witnessing clique of any surviving index at that leaf. It contains the first difficult edge chosen there at every preceding stage. Replaying the rule on the union recovers the same first edge, then the fixed $S$ and the new $U$, inductively. Distinct leaves therefore have distinct codes. Charging a factor $D^{|S|}$ at each restriction, the mass per leaf including its charges is at most
$$
 3D^{|U|}(2^{24}R)^{-|U|}\le\tfrac12(D/R)^k.
$$
The initial mass was at least half. Repeating (27) gives $(2k)^2R\le D(4(n+2k))^2$. Use $R\ge2^{36}k$, $(n+2k)^2\le2n^2+8k^2$ and $4w\le k$ to get $k^3\le wn^2$.

### The price of an adaptive test

Let $G$ be any monotone predicate on $N$ bits. A tree of **guaranteed depth** $h$ starts at a baseline $a$. At each step choose a test $(X,Y;R',k')$ and a substitution $\phi$ by constants or single input bits, with $\phi(\varnothing)\supseteq a$. Require $G(\phi(Y))=1$ and $G(\phi(X))=0$ throughout the supports. For **every** negative sample provide a subtree of guaranteed depth $h-1$ at baseline $\phi(X)$. Tests may vary by node. A price $L$ means $k'R'\ge L$ everywhere.

Write $|a|$ for the number of ones. Each $\phi(Y)$ adds at least $k'$ ones over $\phi(\varnothing)$, since otherwise some negative sample would cover the newly used variables and monotonicity would be contradicted. At each nonconstant position the chance of adding a one on $X$ is at least $R'$ times the chance on $Y$, by (5) for singletons. Summing gives
$$
 \mathbb E|\phi(X)|\ge|\phi(\varnothing)|+k'R'\ge |a|+L.
$$
Induction proves $|a|+hL\le N$. Positions can repeat and overlap across tests.

**Random stopping and variable prices.** At any history a finite strategy can randomize, stop or choose a test. Draw its negative index uniformly, counting repetitions. Then
$$
  \mathbb E\sum_{\text{visited tests }i} k_i R_i \le N-|a|.
  \tag{28}
$$
Choose the charge in $[0,k_iR_i]$ before sampling. By induction the expected future charge is at most $N-\mathbb E|\phi(X)|$ after a test. Including that test gives at most $N-|a|$ by the increment just proved. A mixture preserves the inequality by averaging, and stopping has zero cost. At minimum price $L>0$ the expected step count is at most $(N-|a|)/L$. A depth-$h$ guarantee attains at least $h$ steps.

For graph clique take $L=(2k)(2^{60}k)=2^{61}k^2$ and the hypotheses of (26) on $j,K,n$. The projection in Section 13 supplies a tree starting at the empty graph, of guaranteed depth $B$. Fix one copy at a time, retaining the earlier negative choices and putting zero on later blocks. Only the first step adds the constant edges. By (26),
$$
      (n-K)^2\le 2^{52}BL,\qquad hL\le N
 \tag{29}
$$
for every tree of this price. Thus for $K\le n/2$ the guaranteed depth is optimal up to an absolute factor. At the scale $k=\Theta(\log n)$, taking the logarithm of the guaranteed depth or expected step count can give at most $\log N-2\log\log N+O(1)$. These are limits of this method alone.

**Why the quantifier matters.** The longest individual path can be arbitrarily long. Take $Q\ge(2^{24}R)^{2k}$ disjoint blocks of $256k+3$ vertices, with cross edges zero. Each block has an odd number of edge bits greater than $256k$. Choose $X$ independently on the blocks, uniform subject to even parity within each block. This law has the required independence and never completes a block. Let $Y$ fill one uniformly chosen block and leave the others empty. It satisfies (5) and always has the target clique of size $256k+3$. The all-zero outcome of $X$ permits the same test again. Repeating only after this outcome can give any individual path length, with no comparable guarantee over all outcomes. This example is outside Lean.

## 15. Formal statements and scope

The proof files use Lean 4 and Mathlib. All theorem names below are in the namespace `MonotoneClique`. The [verification guide](https://github.com/joshnunley/monotone-clique/blob/v0.1.0/VERIFY.md) explains the pinned environment, file order, strict compilation and axiom audit.

| Paper | File | Finite statement |
| --- | --- | --- |
| Sections 3–5 | WideCircuits | `WideRun.approx` gives the simultaneous invariant. |
| Sections 6–8 | Main | `wide_uniform`, `wide_clique` and `wide_graph` give the two alternatives, (1) and the graph specialization. |
| Sections 9–10 | Transcript | `Window.cold` and `Window.restricted_gap` give the rare-event implication and the gap used in (20). |
| Section 11 | WireCost | `Window.gap_price` is (20). |
| Section 11 | DirectSum | `Window.random_direct` and `Window.funded_direct` give (22) with the ranked model for the second line. |
| Section 12 | Enhanced | `mixed_graph` gives (25) or (2). |
| Section 12 | BranchBound | `adaptive_graph` and `inverter_graph` give (25) or an explicit bound with the initial scale. |
| Section 13 | ShortClique | `short_branches` and `short_inverters` give (26), the latter for zero special wires. |
| Section 14 | LiteralBound | `Test.projection_limit` and `Test.graph_limit` give (27) and its graph consequence. |
| Section 14 | RealLimits | `Test.graph_real_limit` treats common real preprocessing. |
| Section 14 | Capacity | `TestTree.limit` includes the baseline. `TestProcess.limit` gives (28) with random stopping. |
| Section 14 | ShortClique | `clique_capacity` proves both directions in (29). |

A circuit is built by adjoining a signal computed from available ones. Retaining the set of available functions permits sharing. Each insertion counts a gate even if the function is already present. The model starts with input readings and real constants. The input types for graphs use unordered subsets of exactly the required cardinality. A substitution must implement each coordinate by a constant or a single positive variable when the statement calls for a literal projection. An arbitrary map with the right output value is insufficient.

The estimates with asymptotic notation, comparisons to earlier papers, complexity-class implications and interpretation of the examples are ordinary mathematical deductions or discussion. They are outside the Lean declarations. In particular the formal results neither assume nor resolve unrestricted Boolean circuit lower bounds for clique. All numerical cutoffs have been left explicit so that changing a resource bound or an order of quantifiers can be checked directly.

## References

**[AMS]** N. Alon, A. Moitra and B. Sudakov. [Nearly complete graphs decomposable into large induced matchings and their applications](https://people.math.ethz.ch/~sudakovb/induced-matchings.pdf). *Journal of the European Mathematical Society* 15, 1575–1596, 2013.

**[BM]** J. Błasiok and L. Meierhöfer. [Hardness of Clique Approximation for Monotone Circuits](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CCC.2025.4). CCC 2025, article 4.

**[C]** D. G. Cruz. [A single-output reduction for circuits with few negations](https://eccc.weizmann.ac.il/report/2026/361/). ECCC TR26-361, 2026.

**[F]** M. J. Fischer. [The complexity of negation-limited networks — a brief survey](https://doi.org/10.1007/3-540-07407-4_9). *Automata Theory and Formal Languages*, LNCS 33, 71–82, 1975.

**[J]** S. Jukna. [Combinatorics of Monotone Computations](https://eccc.weizmann.ac.il/report/1998/041/). ECCC TR98-041, 1998.

**[K]** G. Kardeş. [Nearly Optimal Negation Bounds for Monotone Boolean Functions](https://eccc.weizmann.ac.il/report/2026/354/). ECCC TR26-354, 2026.

**[KO]** J. Krajíček and I. C. Oliveira. [On monotone circuits with local oracles and clique lower bounds](https://arxiv.org/abs/1704.06241). arXiv 1704.06241, 2017.

**[LS]** K. Sheshadri. [Exponential lower bounds for DAG-like Lovász–Schrijver proofs with squares](https://arxiv.org/abs/2607.23471v2). arXiv 2607.23471v2, 15 December 2026.

**[Ni]** J. Nistal. [Derandomized sunflowers and a square-root lower bound for monotone real circuits](https://aixiv.online/abs/2612.06097). aiXiv 2612.06097, 16 December 2026.

**[PP]** J. Park and H. T. Pham. [A proof of the Kahn–Kalai conjecture](https://arxiv.org/abs/2203.17207). arXiv 2203.17207, 2022.

**[RV]** S. F. de Rezende and M. Vinyals. [Lifting with Colourful Sunflowers](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CCC.2025.36). CCC 2025, article 36.

**[S]** K. Sheshadri. [Derandomized sunflowers with sharp independence and a square-root exponent for monotone circuits](https://arxiv.org/abs/2608.07611v2). arXiv 2608.07611v2, 16 December 2026. In particular see the DNF comparison and Section 11.
