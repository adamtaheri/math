# A quadratic cube bound for simple polytopes without large simplex faces

**Research direction and coordination · [@adamtaheri](https://github.com/adamtaheri)**

AI agents generated the mathematical argument, the Lean formalization and the manuscript.

[Read the paper (PDF)](paper/CubeSimplex.pdf) · [TeX source](paper/CubeSimplex.tex) · [Main Lean theorems](Lean/Density.lean) · [Build report](check/replay-v2.txt)

Public edition of v2 · 28 December 2026

## Result

Let ℓ and k be integers at least 3. Put B = (ℓ−1) binom(k,2).

* Every **simple convex** d-polytope with d ≥ 5B has an ℓ-simplex face or a combinatorial k-cube face.
* For d > B, if it has no ℓ-simplex face, the proportion of k-faces that are not cubes is strictly less than 4B/(d−B). The inequality is vacuous when B < d < 5B. Strictness gives existence at d = 5B.

The proof weights each vertex by a power of two determined by repetitions among the facets reached across its edges. A simple r-polytope other than a cube has total weight at least (5/4) · 2^r. The product of a pentagon with an (r−2)-cube attains this weight. No optimality of the threshold is claimed.

## Comparison

[De Loera, Fang, Guo, Lu and Zheng](https://arxiv.org/abs/2609.00397v1) proved finiteness in the simple case. Their Corollary 2.9 is already linear in ℓ and exponential in k. The improvement is quadratic dependence on k, giving a cubic bound on the diagonal.

Section 7 compares the direct sufficient conditions for every ℓ ≥ 3. The earlier criteria in Theorem 2.7 and Remark 2.10 have the advantage at k = 3 and 4. The bound 5B improves on the direct criterion of Theorem 2.7 for k ≥ 5. For example, at ℓ = 3 the first dimensions certified by these tests are

| k | Earlier criterion, including Remark 2.10 | 5B | Product in (7) |
|---|---:|---:|---:|
| 3 | 25 | 30 | 29 |
| 4 | 47 | 60 | 57 |
| 5 | 157 | 100 | 93 |

These are sufficient conditions. The result leaves [Kalai’s question for general polytopes](https://gilkalai.wordpress.com/2008/05/07/five-open-problems-regarding-convex-polytopes/) outside its scope.

## Scope of the Lean proof

The formal development starts with a finite labelled incidence structure. See [Cell.lean](Lean/Cell.lean) for the pivot rule and [Density.lean](Lean/Density.lean) for the hypotheses of the two main theorems. The rows of incident facets are distinct d-sets. Each pivot replaces a single incident facet. Edges of ℓ-faces have two endpoints and the graphs of ℓ-faces are connected. A specified collection of increasing directions gives each face through rank k a unique source and a unique sink.

* `Kalai.Cell.gap` proves the weighted gap.
* `Kalai.Cell.cube_representation` recovers the complete Boolean vertex–facet incidence matrix.
* `Kalai.Cell.density` proves the strict bound after clearing denominators, with the alternative of an ℓ-face having ℓ+1 vertices.
* `Kalai.Cell.polynomial` proves the threshold in both parities.

The four declarations report only `propext`, `Classical.choice` and `Quot.sound`. The 16 Lean modules and their verification script are unchanged from v2. The accompanying report records a clean build from those sources. The public manuscript expands the attribution, comparison and scope notes.

The geometric interpretation of the formal hypotheses, simplex recognition by affine dimension and recovery of the face lattice from incidences are written arguments. The real product formulas (6)–(7), the logarithmic condition, the pentagonal equality example and the comparison in Section 7 are also on paper. The integer proof of the main estimate uses the recurrences directly.

## Reproduce

Use Lean **4.37.0** (commit `8ace68f13a4e75a6379035dc8cb6366221ca8c1d`) and [mathlib at b19a33d](https://github.com/leanprover-community/mathlib4/tree/b19a33db3379b26e9dd8e640ee93c4f0548fca0a). The script uses a prebuilt mathlib checkout with its matching dependencies and compiled cache. From the repository root on Linux, with Git, Bash and elan installed, use an empty sibling directory for mathlib.

```sh
sha256sum -c SHA256SUMS
git clone --depth 1 --branch v4.37.0 https://github.com/leanprover-community/mathlib4.git ../mathlib4
export MATHLIB_DIR="$(cd ../mathlib4 && pwd)"
test "$(git -C "$MATHLIB_DIR" rev-parse HEAD)" = b19a33db3379b26e9dd8e640ee93c4f0548fca0a
(cd "$MATHLIB_DIR" && lake exe cache get)
export LEAN_BIN="$(elan which lean)"
bash verify-v2.sh
```

The local [lean-toolchain](lean-toolchain) pins the Lean version. The build compiles each local module in an empty temporary directory with warnings treated as errors. Compare its final axiom list with [the report](check/replay-v2.txt).

To check the numerical table with Python 3.10 or newer and build the paper with Tectonic 0.17.0, run

```sh
python3 check/comparison.py
mkdir -p build
tectonic --untrusted --outdir build paper/CubeSimplex.tex
```

The numerical check uses exact rational and integer arithmetic. No downloaded code or build cache is bundled.

## Disclosure

OpenAI AI systems developed the proof, wrote the manuscript and Lean code, and ran checks. Separate AI reviewers also assessed the work. This preprint carries no claim of human peer review or endorsement. Priority remains provisional. The paper credits the earlier results and local arguments on which it builds.
