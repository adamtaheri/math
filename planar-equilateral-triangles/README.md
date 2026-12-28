[All projects](../README.md) · [Share this project](https://github.com/adamtaheri/math/tree/main/planar-equilateral-triangles) · [Original files](snapshot/)

# Equilateral triangles in the plane

[Paper (PDF)](snapshot/Equilateral.pdf) · [Lean theorem](snapshot/Lean/EuclideanCheck.lean) · [Verification](snapshot/VERIFY.md)

How many equilateral triangles can you make from $n$ points? A triangular lattice clipped to a disk achieves the best possible leading term, even when competing arrangements may put many points on a single line.

Let $E(n)$ be the maximum number of unordered equilateral triples among $n$ distinct points in the Euclidean plane. All sizes and orientations count. The result gives the limit

$$
\lim_{n\to\infty}\frac{E(n)}{n^2}=\frac13-\frac{\sqrt{3}}{4\pi}.
$$

The exact maximum for each finite $n$ is outside the claim. Ábrego proposed this limit and gave the lower bound in 1995. Ábrego and Fernández-Merchant published the construction and conjecture in 2000. LaPierre treated bounded collinearity. This paper proves the matching upper bound without that restriction.

## Check the result

The paper invokes Shao’s theorem. Lean proves the needed estimate directly and covers both the [complex plane](snapshot/Lean/ConjectureOne.lean) and the real plane. Install the [prerequisites](snapshot/VERIFY.md), then run these commands from this project folder.

```sh
cd snapshot
sha256sum -c SHA256SUMS
sha256sum -c SOURCES.sha256
unset LEAN_PATH
elan toolchain install leanprover/lean4:v4.24.0
lake exe cache get
lake env python3 -Bu verify.py
```

Research direction and coordination by [@adamtaheri](https://github.com/adamtaheri). OpenAI Codex generated the argument, Lean formalization, manuscript and verification instructions. [Prior-work comparisons](snapshot/README.md#credit-and-limits) remain incomplete. No priority or human peer review is claimed.

[Source ZIP · v1.0.2 · 6546c306](https://github.com/adamtaheri/planar-equilateral-triangles/archive/6546c306d2b2c8c704c6c24a06a1a564bff43019.zip) · [Check this snapshot](../SOURCES.md)
