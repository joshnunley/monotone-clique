# Contributions and use of AI

**Monotone clique circuits, oracle wires and limited negations**

Joshua Nunley · Research preprint · Version 0.1.0

Joshua Nunley directed the project, set the research priorities, emphasized the search for matching bounds and limitations, requested formal verification and independent review, and authorized release subject to review. OpenAI Codex contributed substantially to the research, software, proofs and text. The lead session used GPT-6.

## Development

Codex investigated the relation between lower bounds for monotone circuits and clique. Starting from work on sparse tests, monotone comparison and limited negations, it developed the transversal construction, the verifier using polynomial products, the clique reductions, the analysis of extra wires and adaptive branches, and the bounds on the method. The [literature discussion](paper/paper.md#2-relation-to-earlier-bounds) identifies the earlier results and the overlap with these arguments. In particular, the polynomial-size negation bound for Boolean half-clique was already proved by Sheshadri.

Codex wrote the Lean formalization using Mathlib, compiled and audited it, wrote the manuscript, generated the diagrams and ran the small examples. The examples illustrate particular parts of the proof and are independent of the formal verification. The repository contains the sources, scripts and build evidence. [VERIFY.md](VERIFY.md) describes the scope and the environment.

## Review

The lead session checked all 46 formal modules in a fresh output directory, with warnings treated as errors and 811 axiom reports. It checked that the declared theorem names, requested reports and saved log agree.

A separate Codex reviewer received the mathematical package without the development conversation. The reviewer pointed out that greedy selection need not maximize the weighted objective in Section 4 when several terms have the same score. The text now uses the maximizer directly, as in the formal proof. The reviewer also supplied the example in Section 14 distinguishing guaranteed depth from individual path length and drew attention to the smaller thresholds implicit in Sheshadri’s packing argument.

The reviewer checked 809 reports against the original sources, ran the examples and compared the main arguments with the literature. After that review the lead session added the random-stopping version of the bound and the embedding of the fixed-depth case, contributing two more reports.

A second fresh Codex reviewer examined the matching construction and the new expected-charge theorem. That review prompted clarification of the supremum and the distinction between guaranteed and expected step counts. Both technical reviews were source reviews. Neither reviewer independently rebuilt Lean.

Independent human verification and peer review are outstanding. No priority claim is made.
