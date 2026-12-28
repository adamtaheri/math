# How the proof was isolated

The package preserves the 20-type statement from a larger branching-process development. Its 47 proof modules form one import graph rooted at `Inverse20.lean`. The audit separately checks that each module supplies a declaration used by the expanded theorem. This is a dependency check for this proof, without a claim that no shorter proof exists.

## The endpoint

`Inverse20.lean` retains the definition `attainable` and the original name and statement of `count20`. The proof of `count20` is specialized directly to one block with sixteen data coordinates. It combines the two disjoint ray counts, transfers the cardinality to the nontrivial inverse laws and applies `clone_binary` at equality of the label counts. The result is on `Fin 20`. This specialization avoids dependencies on statements about other sizes. The new corollary `inverse20` unfolds the positive masses and row mean using the law fields and `Law.sum_mean`. The conversion of the normalization identity reconciles the two finite enumerations of ordered child pairs.

## Dependency files

Every retained dependency declaration keeps its original name, statement and body. Twenty-three dependency files are unchanged. The following table records all edits to the other twenty-three. The extracts also shorten section headings or variable lists when the omitted material was their only use. Paths omit the .lean suffix.

| File | Adaptation |
| --- | --- |
| Frontier/Core | Keep the monomial and its necessary type parameter. |
| Frontier/Model | Omit the unused real-to-extended evaluation lemma. |
| Frontier/Construction | Import Model and retain just Witness. |
| Frontier/Supercritical | Retain the ordered-word monomial identity and the count-mass section except for the unused mean identity. Remove the extra convexity import. |
| Frontier/Inverse | Omit the redundant specialization of the generating-function identity to the observed law. |
| Frontier/Duality | Retain Upper, Inverses, inv_coordinate and inverseHomeomorph. Remove the extra results import and all example constructions. |
| Frontier/Paths | Retain the finite histories, their masses, joint events, path formulas, weight on extinction and joint limit. Omit ancillary survival and monotonicity estimates, the positivity estimate for finite extinction times, and unused limit and conditioning corollaries. |
| Frontier/Reverse | Keep the finite-path converse through PathConjugate.toCount. Omit the unused depth-one joint specialization and subsequent converse-direction corollaries. |
| Frontier/HistoryTree | Omit ancillary extinction measurability, monotonicity and preimage lemmas. Keep populationExtinct and extinct_iff. |
| Frontier/Infinite | Drop one unused import. |
| Frontier/Processes | Import Duality directly in place of two aggregate imports. Keep only count_iff_process and actualInverses. |
| Deep/Decision | Import Frontier.Processes directly. Keep Law.trees and Law.trees_spec. |
| Bridge/Setup | Replace the umbrella import with Deep.Decision. |
| Bridge/Forward | Keep preimage_dies and first_mass. |
| Bridge/Recover | Drop test_iff. |
| Bridge/Equivalence | Drop the redundant equality of sets. |
| Bridge/Hit | Drop the redundant equality of sets. |
| RealBound/Grid | Replace the umbrella import with Mathlib. |
| RealBound/Model | Replace the umbrella import with Mathlib. |
| RealBound/Off | Replace the umbrella import with Mathlib. |
| RealBound/Lift | Import Frontier.Construction, Frontier.Duality and Mathlib directly. |
| RealBound/Clone | Import Frontier.Construction and Bridge.Hit directly. |
| RealBound/Parts | Add the direct Bridge.Hit import. |

## Build and inspection

The package and its manifest use the name `inverse20`. The configured libraries are limited to the four dependency directories and the root theorem. The Lean toolchain and all external revisions are unchanged. The new `verify.py`, `audit/Statements.lean` and `audit/Replay.lean` check this proof package alone. The source digest list and verification transcript were produced for this package. The transcript deliberately contains no local workspace paths.
