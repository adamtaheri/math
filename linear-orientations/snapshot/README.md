# A linear bound for highly connected orientations

Two results about finite simple graphs:

1. For every c ≥ 2, every (42c − 35)-connected graph has a strongly c-connected orientation.
2. For all c, ℓ ≥ 1, every k-connected graph with k > (15c − 12)ℓ has ℓ edge-disjoint c-connected spanning subgraphs.

The proofs are in [linear-orientations-note.pdf](linear-orientations-note.pdf) (6 pages). The note also compares the bounds with earlier ones and says which parts of the proofs were already known.

An AI system found the proofs and wrote the note and the Lean files. No expert has read them yet.

## Lean

[lean/Statements.lean](lean/Statements.lean) states the results using only definitions from Mathlib.

| Result | Theorem in Lean |
|---|---|
| 1 (Theorem 1 of the note) | `Statements.orientation` |
| 2 (Theorem 2 of the note) | `Statements.packing` |
| Removing trees (Section 8 of the note) | `Statements.spanning_trees` |

The file also contains related results that are not in the note.

To check the proofs:

```
cd lean
lake exe cache get
lake build
```

The versions are Lean 4.38.0-rc2 and Mathlib v4.38.0-rc2. The build prints the axioms that each theorem uses. They are Lean's three standard ones: `propext`, `Classical.choice` and `Quot.sound`.
