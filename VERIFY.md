# Checking the proof

## Rebuild

Use Bash, Git, elan, a SHA-256 utility and enough space for Lean and Mathlib. Run from the repository root.

```sh
lake exe cache get
bash scripts/verify.sh
```

The [toolchain](lean-toolchain) specifies Lean 4.33.1. The [manifest](lake-manifest.json) pins Mathlib v4.33.1 at `0df444a360eaa60ab8c11dca51a86af692955474` and fixes its transitive dependencies. The [wrapper](scripts/verify.sh) verifies [source hashes](evidence/lean.sha256) before running [lean/check.sh](lean/check.sh). Use the wrapper for verification. A plain `lake build` does not run these checks.

The [saved log](evidence/lean.log) was produced with `bash scripts/verify.sh --env` on arm64 macOS. That option uses an existing matching compiler and Mathlib environment via PATH and LEAN_PATH. The script compiles all 46 local modules in a fresh temporary directory. Warnings fail the build. It checks each requested axiom report in order. The permitted dependencies are `propext`, `Classical.choice`, `Quot.sound` or none. There are 811 reports. Rebuilding checks the proofs. A log alone cannot establish correctness.

## Audit the statements

The namespace is `MonotoneClique`. Every theorem in this repository has a matching `#print axioms` command. The shell checker also rejects common proof escapes such as admissions and native evaluation. Read the source statements to judge the mathematical model. Formal proofs certify those statements and dependencies.

### Models and quantifiers

* [Model](lean/Model.lean) defines `Clique` on unordered uniform edges. In `WideRun` each real gate has a finite input type of cardinality at most `t` and is monotone on all real vectors, with the pointwise order. `WideCoins` requires `Good` for every input under one finite law. Size bounds apply separately to each coin.
* [MixedModel](lean/MixedModel.lean) counts the fan-in of each special gate and also tracks the number of its comparisons returning true. These quantities have different roles. `MixedCircuit` requires a threshold output.
* [Control](lean/Control.lean) defines adaptive computation. The two children of a branch share the same budget limits. [BranchBound](lean/BranchBound.lean) defines `Inverters` and proves the simulation. [DirectSum](lean/DirectSum.lean) defines `Ranked` using a monotone rank with a separate circuit for each cut. This is an intermediate model. The final results for branches and inverters do not assume that cuts are supplied as part of the input.
* [Compression](lean/Compression.lean) specifies `Test` by sparse probabilities and orthogonality. [ConditionedTests](lean/ConditionedTests.lean) fixes the stronger parameters for `Window`. [Capacity](lean/Capacity.lean) makes each step of `TestTree` supply a continuation for every negative outcome. `TestProcess` additionally allows finite random mixtures, different rewards at different nodes and variable stopping. Its bound concerns the expected sum with each negative index drawn uniformly at its node. Both bounds only apply to the specified tests and substitutions.

### Following the dependencies

| What to inspect | Starting points |
| --- | --- |
| Score comparison and approximation at a gate | [Transfer](lean/Transfer.lean), [OrderedComparison](lean/OrderedComparison.lean), [Scores](lean/Scores.lean), [JointWitnesses](lean/JointWitnesses.lean), [WideCircuits](lean/WideCircuits.lean) |
| Existence of labels, verifier and vertex cost | [Transversals](lean/Transversals.lean), [Labels](lean/Labels.lean), [Certificates](lean/Certificates.lean), [AdditiveFFT](lean/AdditiveFFT.lean), [Verifier](lean/Verifier.lean), [Encoding](lean/Encoding.lean), [Main](lean/Main.lean) |
| Comparing many threshold requirements | [WitnessSampling](lean/WitnessSampling.lean), [Simultaneous](lean/Simultaneous.lean), [SmallCores](lean/SmallCores.lean), [Transcript](lean/Transcript.lean) |
| Cost per copy, adaptive potential and dense matching construction | [WireCost](lean/WireCost.lean), [DirectSum](lean/DirectSum.lean), [Packing](lean/Packing.lean), [Matchings](lean/Matchings.lean), [Enhanced](lean/Enhanced.lean) |
| Shorter clique and matching test count | [Grouping](lean/Grouping.lean), [Compact](lean/Compact.lean), [TestPacking](lean/TestPacking.lean), [ShortScale](lean/ShortScale.lean), [ShortClique](lean/ShortClique.lean) |
| Limits on individual tests | [LiteralBound](lean/LiteralBound.lean), [Conditioning](lean/Conditioning.lean), [TraceCounting](lean/TraceCounting.lean), [RealLimits](lean/RealLimits.lean) |

See [Section 15](paper/paper.md#15-formal-statements-and-scope) and the [result index](metadata/results.json). The formal endpoints are finite inequalities. For the asymptotic in Theorems 2 and 3 choose the integer `a` before the graph size, and let the cutoff depend on it. Theorem 4 uses `j ≥ 2^64` and a separate room hypothesis. The display in the abstract is a deduction from the finite statements. The literature discussion, computational examples, asymptotic notation and complexity-class implications are outside the formal scope.

## Examples, integrity and paper

~~~sh
python3 scripts/examples.py
shasum -a 256 -c evidence/artifacts.sha256
~~~

The [standard-library examples](scripts/examples.py) check two tiny projections on every input and enumerate comparable input pairs in a two-branch computation, checking the potential inequality for three costs. They illustrate the combinatorics with small parameters outside the lower-bound range. See [the log](evidence/examples.log). No Lean proof depends on the examples. On GNU systems use `sha256sum -c` for verification.

To typeset the standalone source, run `pdflatex paper.tex` twice in [the paper directory](paper/paper.tex) with TeX Live including TikZ. This produces the article with plain page numbers. To regenerate the distributed version from [Markdown](paper/paper.md), run `python3 paper/render.py` from the repository root with Python 3.11+, [the listed packages](paper/requirements.txt), Pandoc 3 and TeX Live. The renderer writes the TeX file and adds running headings and metadata to the PDF. Output can vary across machines. Check hashes before rebuilding.
