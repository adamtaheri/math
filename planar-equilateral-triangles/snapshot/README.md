# Equilateral triangles in the plane

**[@adamtaheri](https://github.com/adamtaheri)** · Research direction and coordination

OpenAI Codex generated the mathematical argument, Lean formalization and manuscript.

Let $E(n)$ be the greatest number of unordered equilateral triples in a set of $n$ distinct points in the Euclidean plane. All side lengths and orientations count. The upper bound holds uniformly over all such sets, with no condition on how many points lie on one line. Together with the known lower bound, it gives

$$
\lim_{n\to\infty}\frac{E(n)}{n^2}=\frac13-\frac{\sqrt{3}}{4\pi}.
$$

Read the [three-page paper](Equilateral.pdf) or its [LaTeX source](Equilateral.tex). The [verification guide](VERIFY.md) gives dependencies, commands and the scope of the kernel check.

## Where the upper bound comes from

A rotation through 60 degrees turns the count into a three-variable equation. There are $n$ diagonal solutions and three ordered solutions for each equilateral triple. Shao’s theorem controls the count when no line contains a large fraction of the points. Section 2 removes heavily populated lines, bounds the solutions crossing between the two parts and uses the direction of an ordered pair to control solutions entirely on the removed lines.

## What the Lean statements count

- [ConjectureOne.lean](Lean/ConjectureOne.lean) gives the limit in the complex plane. The declaration `equilateral_triangles_in_the_plane` expands the count directly. Every qualifying subset has three distinct points and one common positive distance.
- [EuclideanCheck.lean](Lean/EuclideanCheck.lean) gives the equivalent statement `RealPlaneCheck.real_plane` on the real Euclidean plane. It filters the three-element subsets and transfers the count through an isometry.
- [Specification.lean](Lean/Specification.lean) ties the count to the maximization over sets of exactly the specified size. Attainment and domination of competitors define the quantity whose limit is taken. The claim is asymptotic only.

The article invokes Shao’s Theorem 2.1. Lean proves the needed concentration estimate directly. [The formal condition](Lean/EqTop.lean) counts points satisfying $z=p\bar z+q$ with $p\ne0$, using the predicate in [Lines.lean](Lean/Lines.lean). In `Equi.equilateral`, the inputs to `Equi.equilateralLimit` are `Equi.line_capture` and `Equi.Grid.diskLower`. The [conditional comparison](Lean/Comparison.lean) is a separate implication. Neither endpoint assumes an inverse theorem.

## Credit and limits

The matching upper bound is the subject of this paper. [Ábrego’s UNAM thesis (1995)](https://repositorio.unam.mx/contenidos/422206), Conjecture 2, already gives the proposed limit and the lower bound from a triangular lattice in a disk. [Ábrego and Fernández-Merchant (2000)](https://doi.org/10.1007/PL00009486) give the construction and state Conjecture 1. See [Theorem 4 and Conjecture 1 in the authors’ text](https://www.csun.edu/~sf70713/publications/equilateral.pdf#page=7).

[Ábrego, Fernández-Merchant, Katz and Kolesnikov (2016)](https://arxiv.org/pdf/1501.00076v2#page=3) used complex coordinates in the planar pattern problem and obtained the earlier upper coefficient $2/9$. LaPierre’s December 2026 result treats bounded collinearity. [Shao (2014), Theorem 2.1](https://arxiv.org/pdf/1308.2247v1#page=4), supplies the structural input for the short proof, with three roles that may overlap and error normalized by the squared size of their union.

The formal argument draws on the additive-energy decomposition of [Green and Sisask (2008), Proposition 3.2](https://arxiv.org/abs/0709.4432v1), Plünnecke–Ruzsa estimates in [Mathlib](https://github.com/leanprover-community/mathlib4/tree/v4.24.0), and the rearrangement work of Riesz, Sobolev and Brascamp–Lieb–Luttinger. See also [Petridis (2012)](https://arxiv.org/abs/1101.3507v3) on product-set estimates. A separate [Lean development of Riesz rearrangement](https://github.com/google-deepmind/formal-papers/blob/da9b15ab8c9721efc19d9b9763e6ece65ddc7db7/PaperLib/MeasureTheory/Function/RieszRearrangement.lean) exists. This proof uses its own rearrangement modules.

Priority remains unresolved. Full-text comparisons with the 1997 UNAM volume and the theses of [Kolesnikov (2015)](https://hdl.handle.net/10211.3/140428) and [Sapozhnikov (2017)](https://hdl.handle.net/10211.3/195033) remain incomplete.

## Contributions and verification

[@adamtaheri](https://github.com/adamtaheri) directed and coordinated the research. OpenAI Codex generated the mathematical argument, Lean formalization and manuscript. Codex also prepared this edition and its verification instructions. Kernel checking concerns the formal declarations. The interpretation of the statements, the exposition and the historical attribution require separate judgment.
