# 1,114,111 inverse laws for a 20-type branching process

**Research direction and coordination · [@adamtaheri](https://github.com/adamtaheri)**

OpenAI Codex agents developed the mathematical argument, implemented the Lean proofs, wrote the manuscript and performed verification. Claude reviewed the earlier argument and identified related work. These are AI contributions. We make no claim of human peer review, endorsement or priority.

[Six-page paper](paper/inverse-laws.pdf) · [Editable LaTeX](paper/inverse-laws.tex) · [Lean theorem](Inverse20.lean) · [Verification transcript](verification.log) · [Version 1.0.0](https://github.com/adamtaheri/inverse-branching-laws/releases/tag/v1.0.0)

## Exact result

For **every real ε > 0** there is a branching law on twenty labelled types with exactly **1,114,111 distinct nontrivial inverse offspring-count laws** under extinction conditioning. Every parent dies childless with the same positive probability b. Otherwise it has two children. Every ordered pair of child types has positive probability for every parent. Each row of the mean matrix sums to 2(1 − b), strictly below both ε and 1.

Start with [Inverse20.lean](Inverse20.lean). The theorem `«GL».Excess.count20` gives the exact finite cardinality on `Fin 20`. The corollary `«GL».Excess.inverse20` displays the mass, normalization and mean conditions explicitly. Both use [Witness](Frontier/Construction.lean), which includes the regularity, subcriticality, nonsingularity and generating-function conditions in [Law.Admissible](Frontier/Model.lean).

## What is counted

[GeneralInverse](Bridge/Hit.lean) is a predicate on functions C from an initial type and a vector of twenty natural numbers to a real mass. It excludes the observed count law. A candidate may initially have arbitrary support on count vectors. It must admit probability measures on the infinite population paths starting with one ancestor of each possible type. The first generation must have the specified masses. The [splitting identity](Bridge/Recover.lean) models independent descendant populations. Hitting zero must have positive probability, and conditioning on that event must give the observed population path law for each initial type. The count distinguishes labelled functions C. Reordering siblings or changing a witnessing measure adds no multiplicity.

## Proof map

1. [Positive eigenrays](RealBound/Parts.lean) separate into two cases. At the exceptional level [the first count](RealBound/ZeroExact.lean) is 1,048,576. Away from it [the second count](RealBound/OffExact.lean) is 65,535.
2. [LiftRay](RealBound/LiftRay.lean) and [Lift](RealBound/Lift.lean) give a binary law with the desired mean ceiling. The upper fixed points are in bijection with those rays.
3. [The count-law correspondence](Frontier/Inverse.lean), [conditioning on infinite trajectories](Frontier/Processes.lean) and [the unrestricted converse](Bridge/Hit.lean) identify exactly the nontrivial inverse laws.
4. [Relabelling](RealBound/Clone.lean) transfers the count to `Fin 20`. The two label sets here have equal cardinality.

The quadratic grid in [Grid](RealBound/Grid.lean) is credited there to [DannyExperiments](https://doi.org/10.5281/zenodo.21875290). [ADAPTATIONS.md](ADAPTATIONS.md) details the extraction.

## Scope and attribution

The common death probability and small mean apply to the **observed** law. Candidate death probabilities can vary by type. With observed death mass b and upper fixed point q, the inverse mass for no offspring from type i is b/qᵢ. This separates distinct labelled inverse laws even after sibling order is forgotten.

- [Gwynne and Liu, Propositions 2.1–2.2 and Example 1.5](https://arxiv.org/pdf/2411.06301) give the extinction tilt and earlier multiplicity examples. See also [Jagers and Lagerås, Theorem 1](https://arxiv.org/pdf/0712.1872) for forward conditioning and [Poudevigne and Thévenin, §9](https://arxiv.org/pdf/2503.11501#page=26) for a combinatorial lower bound on preimages of a tilt map with larger offspring sizes.
- [DannyExperiments](https://github.com/DannyExperiments/ottaviani-shapiro-sos-counterexample/blob/b778a50ee4d9ec0ad217dcf7ab23a9ce1b020eba/paper/manuscript.tex#L118-L176) supplied the quadratic grid and independent-block idea. This proof uses one block.
- Our [equilibria companion](https://github.com/adamtaheri/real-simplex-equilibria/tree/dcb764939d0aff629fb510cabf13106c8275c025) already gives the positive tensor and its exact ray count. The result here realizes these rays as inverse **branching laws** with the observed mean as small as prescribed and proves equality of the extinction-conditioned population path laws. The shared tensor calculation is included for completeness.
- The count exceeds 2²⁰ − 1 by 65,536. The finiteness of the positive real set is compatible with positive-dimensional complex solution sets. The degree comparison and complex explanation on page 6 are written arguments. No optimality, least dimension or generic counterexample is asserted.

## Reproduce

Use Linux with Git, elan, Python 3.10 or later and several GB of free space. Run these commands in the directory containing this README. Lean and Mathlib are pinned at 4.24.0.

```sh
sha256sum -c RELEASE-SHA256SUMS
sha256sum -c SHA256SUMS
lake exe cache get
lake env python3 -X utf8 verify.py
```

For lower memory use, append `--jobs 1` to the last command. If the default Mathlib cache is unavailable, this Mathlib version supports `USE_FRO_CACHE=1 lake exe cache get`. The recorded run used three Lean processes and local package paths for the same nine pinned public dependencies, with the alternate Mathlib cache. No precompiled project objects are required.

The verifier checks source digests and import closure, rebuilds every proof module in a fresh directory with warnings treated as errors, and prints the definitions, theorem statements and individual axiom reports. It then reads the rebuilt modules as data and replays their logical declarations against a fresh Mathlib environment. Lean generates six partial executable companions to the recursive history definitions. The driver identifies them by name, excludes them from kernel replay and verifies that no replayed declaration depends on them. It checks repeated generated names for identical types, bodies and universe parameters. The only allowed transitive axioms are `propext`, `Classical.choice` and `Quot.sound`.

This verification uses Lean's own 4.24.0 kernel on a second pass. It trusts the pinned external libraries and does not assess priority. See [verification.log](verification.log) for the recorded run.

The clean run rebuilt all **47 proof modules** and replayed **675 distinct logical declarations**. All 47 modules contribute to the theorem. There were two repeated generated declarations and six excluded runtime helpers. The axiom traversal found just the three standard axioms above. The pinned Mathlib revision is `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. The original larger development was narrowed to the dependencies of this example. See [the extraction notes](ADAPTATIONS.md) for the specialization and retained statements.

To rebuild the PDF with pdfLaTeX and TikZ installed, run `pdflatex inverse-laws.tex` twice in `paper/`. The release checksums cover the distributed PDF. PDF generation timestamps may differ on a local rebuild.
