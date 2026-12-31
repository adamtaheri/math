# Mathematics

Fourteen mathematics projects with papers, proofs and reproducible checks. **Open a project title to share its folder.** Each folder explains the result, its limits and how to check it.

[Graphs](#graphs) · [Geometry](#geometry) · [Probability and population models](#probability-and-population-models) · [Information theory](#information-theory) · [Dynamics](#dynamics)

## Graphs

### [Rainbow paths with six edges](six-edge-rainbow-path/)

In a simple graph on *n* vertices with more than *3n* edges, every proper edge coloring gives a path of six edges with six different colors.

[Paper](six-edge-rainbow-path/snapshot/paper.pdf) · [Lean proof](six-edge-rainbow-path/snapshot/Extremal.lean)

### [Induced even cycles in planar graphs](planar-induced-even-cycles/)

For each fixed even length from six onward, which planar graphs contain the most cycles with no extra edges between their vertices? The result gives the top two distinct counts and all ties for sufficiently large graphs.

[Paper](planar-induced-even-cycles/snapshot/paper/SaveryEven.pdf) · [Lean theorem](planar-induced-even-cycles/snapshot/proof/PlanarTopTwo.lean)

### [Orienting highly connected graphs](linear-orientations/)

In a sufficiently connected network, every edge can be made one-way while keeping all remaining vertices mutually reachable after a prescribed number of failures. The paper gives a linear bound and a second bound for packing connected spanning subgraphs.

[Paper](linear-orientations/snapshot/linear-orientations-note.pdf) · [Lean statements](linear-orientations/snapshot/lean/Statements.lean)

### [Stable matchings for nine couples](nine-couple-stable-matchings/)

For nine men and nine women with complete strict preferences, the maximum number of stable perfect matchings is **420**. A computer-assisted proof shows that Tohid Atashbar’s example is optimal.

[Paper](nine-couple-stable-matchings/snapshot/M9-Taheri.pdf) · [Checks](nine-couple-stable-matchings/snapshot/reproduce/README.md) · [Zenodo](https://doi.org/10.5281/zenodo.25774326)

### [A 5-connected planar counterexample to the Albertson–Berman conjecture](five-connected-induced-forests/)

A 5-connected planar triangulation on 267 vertices has largest induced forest of order 133, answering Problem 5.2 of Cames van Batenburg, Goedgebeur and Jooken by refuting the half-forest guarantee in this class. The written proof is accompanied by Lean checks of the literal graph and finite certificates; the geometric and topological implications are written arguments.

[Paper](five-connected-induced-forests/preprint.pdf) · [Reproducibility guide](five-connected-induced-forests/README.md) · [Lean theorem](five-connected-induced-forests/verification/Answer.lean)

## Geometry

### [Equilateral triangles in the plane](planar-equilateral-triangles/)

How many equilateral triangles can *n* points form? A triangular lattice cut to a disk achieves the best possible leading term, even when competing arrangements can place arbitrarily many points on a line.

[Paper](planar-equilateral-triangles/snapshot/Equilateral.pdf) · [Lean theorem](planar-equilateral-triangles/snapshot/Lean/EuclideanCheck.lean)

### [Cube and simplex faces of simple polytopes](simple-polytope-cube-simplex/)

In high enough dimension, a simple convex polytope must have a large simplex face or a face with the structure of a cube. The dimension bound grows quadratically with the requested cube dimension.

[Paper](simple-polytope-cube-simplex/snapshot/paper/CubeSimplex.pdf) · [Lean theorems](simple-polytope-cube-simplex/snapshot/Lean/Density.lean)

## Probability and population models

### [Letac’s dice problem with one lighter label](letac-one-light/)

Two independent dice give every possible sum the same probability. If at most one label on the first die is less likely than its most likely label, both dice must be fair. The general case of Green’s Problem 28 remains open.

[Written proof](letac-one-light/snapshot/Proof.md) · [Lean theorems](letac-one-light/snapshot/Letac/OneLight.lean)

### [Reconstructing branching laws from extinction](inverse-branching-laws/)

How much can extinction hide about reproduction? In a model with 20 types, exactly 1,114,111 other offspring laws produce the same population history in distribution when conditioned on extinction.

[Paper](inverse-branching-laws/snapshot/paper/inverse-laws.pdf) · [Lean proof](inverse-branching-laws/snapshot/Inverse20.lean)

### [Real isolated equilibria under arbitrary transmission](real-simplex-equilibria/)

A population with 20 types can have exactly 1,114,111 isolated equilibrium mixtures. Adding one type allows equal fitness across types while preserving the equilibria in one-to-one correspondence.

[Paper](real-simplex-equilibria/snapshot/report.pdf) · [Lean proof](real-simplex-equilibria/snapshot/Transmission.lean) · [Attribution](real-simplex-equilibria/snapshot/attribution.pdf)

## Information theory

### [Attainment in countable Rényi quantization](renyi-quantization-attainment/)

When a compression rule has a fixed entropy budget, can it attain the lowest possible average error? The paper gives a sufficient condition for atomless sources and an exact threshold for centered spherical Gaussians.

[Paper](renyi-quantization-attainment/snapshot/attainment.pdf) · [General proof](renyi-quantization-attainment/snapshot/lean/Minimum.lean) · [Gaussian proof](renyi-quantization-attainment/snapshot/lean/Gaussian.lean)

## Dynamics

AI systems reviewed these three written research preprints. Each includes reproducible finite checks. None claims Lean verification or human peer review.

### [Sharp thresholds for pressure derivatives](pressure-derivatives/)

A fixed four-symbol model gives a counterexample to Ma and Pollicott’s Theorem 1.1. Its pressure stays analytic even as its curvature becomes arbitrarily large.

[Paper](pressure-derivatives/snapshot/derivatives.pdf) · [Source](pressure-derivatives/snapshot/derivatives.tex) · [Checks](pressure-derivatives/snapshot/README.md#reproduction)

### [Prescribing zero-temperature subaction limits](subaction-intervals/)

Choose an interval in the allowed range. A single fixed model can make the comparison between two favored states approach exactly that set of values as the system cools.

[Paper](subaction-intervals/snapshot/intervals.pdf) · [Source](subaction-intervals/snapshot/intervals.tex) · [Checks](subaction-intervals/snapshot/README.md#reproducing-the-checks)

### [Zero-temperature limits and balanced tropical eigenpairs](balanced-eigenpairs/)

Two separate criteria tell when rare-event probabilities have a consistent exponential rate. A second result characterizes which pairs of limits can be realized by varying the potential.

[Paper](balanced-eigenpairs/snapshot/selection.pdf) · [Source](balanced-eigenpairs/snapshot/selection.tex) · [Checks](balanced-eigenpairs/snapshot/README.md#checks)

## Sources and checks

[Download all fourteen projects (ZIP)](https://github.com/adamtaheri/math/archive/refs/heads/main.zip) · [Pinned sources and integrity checks](SOURCES.md)

Most projects keep their source files in `snapshot/`; the 5-connected planar graph project provides separate `source/` and `verification/` directories. Projects that use Lean have separate build environments. Follow the individual project instructions for dependencies and verification. The integrity checks compare files with the pinned sources. This collection makes no new claim of proof verification, priority, human peer review or endorsement.

Research direction and coordination by [@adamtaheri](https://github.com/adamtaheri). AI systems contributed mathematical arguments, Lean formalizations, manuscripts and checks. Each project describes those contributions and credits earlier work.
