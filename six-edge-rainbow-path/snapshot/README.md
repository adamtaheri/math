# The rainbow Turán number of the six-edge path

**[@adamtaheri](https://github.com/adamtaheri)** directed and coordinated the research. AI agents developed the mathematical argument, implemented the searches, wrote the Lean formalization and manuscript, and performed computational checks and review.

**Public edition 3.1 · 28 December 2026**  
[Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Lean theorem](Extremal.lean) · [Reproduction guide](VERIFY.md) · [Checksums](SHA256SUMS)

## The result

Every finite simple graph on *n* vertices with more than *3n* edges contains, under every proper edge coloring, a path on seven distinct vertices whose six edges have pairwise distinct colors. There is no restriction on the palette.

This gives the upper bound in the six-edge case of [Halfpap’s Conjecture 1.4](https://arxiv.org/pdf/2210.03376#page=2). Here a path’s length is its number of edges. A single positive excess over *3n* would persist and grow under disjoint copies, so even the conjectured additive-error upper bound forces the precise inequality.

## What the proof checks

The proof reduces a minimum counterexample to four local exclusions at vertices of degree at least seven. It then bounds the loss when a low-degree vertex divides its deficit among high-degree neighbors. Section 5 gives a direct search. Section 6 describes the independent certificate argument in Lean.

- [Rainbow6.six_edges_unordered](Extremal.lean) takes colors on actual unordered edges, with properness and the strict edge bound. Its conclusion explicitly lists the seven distinct vertices, six adjacencies and six distinct colors.
- `Rainbow6.maximum` and `Rainbow6.bounds` prove attainment of the maximum and the bounds **96⌊n/32⌋ ≤ ex\*(n, P₆) ≤ 3n**. The formalized folded-cube construction gives equality when 32 divides *n* and a gap of at most 93.
- The 38 Lean files are the verified version 3 sources. All 407 certificate parts use `decide +kernel`. The [recorded axiom reports](lean.out) list only `propext`, `Classical.choice` and `Quot.sound`. The proof depends on Lean and its imports. The C++ searches, Python scripts and their output logs are optional checks. No external solver verdict is assumed.
- [Verification instructions](VERIFY.md) pin Lean 4.37.0 and Mathlib, explain the kernel replay and give separate checks for search, regeneration and typesetting.

## Earlier work and sharpness

[Halfpap](https://arxiv.org/abs/2210.03376) proved the five-edge upper bound. The [6 December hypercube result by thriller1982](https://github.com/thriller1982/rainbow-path-six/tree/v1.0.0) covers nonempty subgraphs of Boolean hypercubes with arbitrary proper colorings, including the boundary at *3n* edges. The [Lean statements](https://github.com/thriller1982/rainbow-path-six/blob/v1.0.0/RainbowSix/Main.lean) explicitly require cube adjacency. That proof was not independently replayed here.

[Johnston and Rombach, §3 and Question 6.2](https://arxiv.org/pdf/1901.03308#page=4) discuss [Schrijver’s regular case](https://homepages.cwi.nl/~lex/files/rainbowpath.pdf). In a properly *D*-edge-colored *D*-regular graph with *D* ≥ 7, keeping any seven color classes reduces the question to their 7-regular case. The theorem here allows irregular degrees and additional colors.

The lower construction in [Johnston and Rombach, Theorem 3.1](https://arxiv.org/pdf/1901.03308#page=3) is prior work. Page 2 also gives a **written** specialization of the known zero-sum construction described by [Schrijver, footnote 1](https://homepages.cwi.nl/~lex/files/rainbowpath.pdf) and [Bucić et al., §8](https://arxiv.org/pdf/2503.01825#page=29). The translations 1, 2, 3, 4, 8 and 12 on four-bit vectors yield a 16-vertex graph with 48 edges. It gives **48⌊n/16⌋**, equality for multiples of 16 and gap at most 45. These improved lower-bound details are outside the supplied Lean claims.

## Status

This release is limited to the six-edge path problem. The public edition clarifies the exposition and attribution of version 3. Priority remains provisional. The result has received AI-assisted checks. No human peer review or endorsement is claimed.
