# Attainment in countable Rényi quantization

**[@adamtaheri](https://github.com/adamtaheri)** directed and coordinated the research. AI agents generated the mathematical argument, Lean formalization and manuscript. Claude provided an additional AI review of the earlier work. No human verification, peer review or endorsement is claimed. Historical priority remains provisional.

[Read the five-page paper](attainment.pdf) · [LaTeX source](attainment.tex) · [General theorem](lean/Minimum.lean) · [Gaussian theorem](lean/Gaussian.lean)

## The two results

Consider a deterministic Borel map from Euclidean $\mathbb R^d$ to itself, with at most countable image and finite expected $p$th power of Euclidean error. Write $m_y$ for the probability of each distinct output value. The entropy constraint in nats per vector is

$$
-\frac{\log \sum_y m_y^q}{q-1}\le R.
$$

Take $d\ge 1$, $p>0$, $1<q<\infty$ and $0<R<\infty$.

* **General attainment.** For every atomless Borel probability, if $q<1+p/d$, a map attains the infimum. No moment condition on the source is required.
* **Centered spherical Gaussian.** For covariance $I_d/(2b)$ with $b>0$, the infimum is attained exactly when $q<1+p/d$. The threshold itself belongs to the nonattainment range.

Countable includes finite. The general theorem does not prescribe the number of outputs. The paper makes no general assertion at the threshold and no claim about high-rate asymptotics.

## Context

[Kreitmeier (2010), Theorem 3.1](https://www.kybernetika.cz/content/2010/1/96/paper.pdf) already states existence for the scalar uniform interval through $q=1+p$ and nonexistence above it for $p>1$. The Gaussian endpoint differs. [Kreitmeier and Linder (2011), Lemma 2.3, equation (6)](https://tamas-linder.github.io/pdf/KrLi11.pdf) give an equality of infima with a finite interval convention under their scalar moment and atomlessness assumptions. Equal infima alone do not imply an attained finite minimum. See also [Kreitmeier (2011), Propositions 2.2 and 4.2](https://d-nb.info/1068501030/34).

[Bouchitté, Jimenez and Mahadevan](https://cvgmt.sns.it/media/doc/paper/1016/Bou.Jim.Raj.pdf) give prior power-sum and relaxation arguments and a related critical exponent. Page 5 of the paper gives the scope and additional references. No first-discovery claim is made.

## Reproduce the formal checks

Use Linux, Git, Bash, Python 3.11 or later and [elan](https://github.com/leanprover/elan). The toolchain file pins Lean 4.24.0. The Lake configuration pins Mathlib at [f897ebcf72cd16f89ab4577d0c826cd14afaafc7](https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7) and the manifest pins its dependencies. In a fresh checkout or extracted archive, run from the project root

```sh
sha256sum -c SHA256SUMS
lake exe cache get $(cat tools/imports.txt)
lake env bash check.sh
```

If the default Mathlib cache is unavailable, the pinned version also supports `USE_FRO_CACHE=1` for its alternate mirror. An offline installation with the same Lean on PATH and absolute compiled Mathlib and dependency paths on LEAN_PATH can run `bash check.sh` directly. The release checks used preprovisioned dependencies.

`check.sh` compiles both proof files with warnings treated as errors into a fresh directory under `.build`. It then runs [the verifier](tools/verify.py) and [Lean replay](tools/Kernel.lean). The expected results are

- 171 distinct local declarations, including 145 theorems and 26 definitions, with no duplicates
- only `propext`, `Classical.choice` and `Quot.sound` across the local declarations
- two expected kernel type mismatches from intentionally corrupted in-memory copies of the target proofs
- `LOCAL KERNEL REPLAY PASSED`, followed by 92 public theorem and lemma axiom checks and the printed target types

The two public targets are `Attain.minimum` and `Attain.gaussian`. Inspect `BallLaw.costs` in `lean/Minimum.lean` for the exact model, including the integrability requirement. The latter theorem specializes the density to the centered Gaussian. The proofs include the allocation, density comparison and strict loss estimates used to derive these statements.

The replay loads the external imports first, then rechecks all local proof-module declarations with Lean's own kernel and compares types and bodies. It trusts the Lean toolchain, imported library objects and checking environment. It does not rebuild all of Mathlib, certify the checking scripts, establish novelty or check the written exposition line by line.

## Build the paper

Use pdfLaTeX with Latin Modern, AMS packages, geometry, xcolor, fancyhdr, microtype and hyperref. With the release TeX environment, these commands produced identical PDFs in two directories. Other TeX distributions or fonts may change the bytes.

```sh
export SOURCE_DATE_EPOCH=1798416000
pdflatex -halt-on-error attainment.tex
pdflatex -halt-on-error attainment.tex
```

The version 1.0.0 ZIP contains the paper, source, verification tools, dependency pins and file checksums. No compiled Lean objects are distributed.
