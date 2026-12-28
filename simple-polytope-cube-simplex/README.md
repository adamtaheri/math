[All projects](../README.md) · [Share this project](https://github.com/adamtaheri/math/tree/main/simple-polytope-cube-simplex) · [Original files](snapshot/)

# Cube and simplex faces of simple polytopes

[Paper (PDF)](snapshot/paper/CubeSimplex.pdf) · [Lean theorems](snapshot/Lean/Density.lean) · [Verification](snapshot/README.md#reproduce)

In high enough dimension, a simple convex polytope must have a large simplex face or a face with the same pattern of vertices, edges and higher faces as a cube. The cube face’s edges need not have equal lengths.

For integers $\ell,k \ge 3$, set $B=(\ell-1)\binom{k}{2}$. Every simple convex polytope of dimension $d \ge 5B$ has an $\ell$-simplex face or a combinatorial $k$-cube face. For $d>B$ without an $\ell$-simplex face, the proportion of noncube $k$-faces is strictly below $4B/(d-B)$.

De Loera, Fang, Guo, Lu and Zheng already proved finiteness for simple polytopes. The bound $5B$ grows quadratically in $k$. Their [earlier criteria](snapshot/README.md#comparison) remain better for $k=3,4$. The paper makes no claim of optimality and leaves Kalai’s question for general polytopes unresolved.

## Check the result

Lean proves the finite incidence argument. The paper explains the geometric hypotheses and how to recover faces from incidences. Use Lean 4.37.0 and export `MATHLIB_DIR` with the absolute path of the [pinned, compiled Mathlib checkout](snapshot/README.md#reproduce). Run these commands from this project folder.

```sh
cd snapshot
sha256sum -c SHA256SUMS
export LEAN_BIN="$(elan which lean)"
bash verify-v2.sh
```

Research direction and coordination by [@adamtaheri](https://github.com/adamtaheri). OpenAI agents developed the proof, formalization and manuscript and ran checks. Separate AI agents reviewed the work. Priority remains provisional. No human peer review is claimed.

[Source ZIP · v2.0.0 · 73261e77](https://github.com/adamtaheri/simple-polytope-cube-simplex/archive/73261e779d38b9eea28a4f9e639bd31cb9377dd2.zip) · [Check this snapshot](../SOURCES.md)
