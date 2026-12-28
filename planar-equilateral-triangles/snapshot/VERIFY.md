# Reproduce the checks

**28 December 2026 UTC** · Linux x86-64

Use a clean copy of the extracted directory. Install Git, Elan, Python 3.10 or later, curl, tar, zstd and GNU coreutils. The Python verifier uses only the standard library. Allow several gigabytes of disk space for Lean and the Mathlib cache. You need network access to fetch public dependencies. No compiled project files are distributed.

## 1. Check the files

From the directory containing this guide, inspect [verify.py](verify.py), [Claims.lean](Lean/Claims.lean) and [Replay.lean](Lean/Replay.lean). Then run

```sh
sha256sum --check --strict SHA256SUMS
sha256sum --check --strict SOURCES.sha256
```

The first list covers the payload except for itself. The second lists every Lean source. Stop on any mismatch. These checks detect changes to the listed bytes. Authenticating a downloaded copy also requires an independently obtained digest.

## 2. Prepare Lean and Mathlib

The [toolchain file](lean-toolchain) selects Lean 4.24.0, commit `797c613eb9b6d4ec95db23e3e00af9ac6657f24b`. The [Lake configuration](lakefile.toml) selects Mathlib v4.24.0, commit `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. The [Lake manifest](lake-manifest.json) lists the exact Git revisions for Mathlib and its eight dependencies.

```sh
unset LEAN_PATH
elan toolchain install leanprover/lean4:v4.24.0
lean --version
lake exe cache get
git -C .lake/packages/mathlib rev-parse HEAD
```

Check that the versions match the commits above. If the default cache is unreachable, Mathlib v4.24.0 also supports `USE_FRO_CACHE=1 lake exe cache get`. A prepared Mathlib environment at the same revisions can supply the imports directly.

## 3. Run the proof check

```sh
lake env python3 -Bu verify.py
```

Set `JOBS=1` before the command to reduce parallelism. The driver verifies 50 Lean source files. It rebuilds 48 mathematical modules in a fresh directory with `--trust=0 -DwarningAsError=true`. Build order may vary.

Compare the printed statements with [the paper](Equilateral.pdf), especially the cardinality, positive common distance, quantification over competitors and the limit at infinity. All three inspected declarations must report only `propext`, `Classical.choice` and `Quot.sound`.

- `Equi.conjecture_one` specifies the maximum using the unordered count.
- `equilateral_triangles_in_the_plane` expands that count in the complex plane.
- `RealPlaneCheck.real_plane` uses the metric on two-dimensional real Euclidean space.

The first replay checks the 47 modules needed by the complex statement. The second includes the real-plane formulation. [Replay.lean](Lean/Replay.lean) rejects new axioms, duplicate names, unsafe or partial declarations and checks that replay covered every project declaration. A successful run ends with `All requested checks passed.` Treat a missing confirmation or nonzero exit as a failed verification.

### Verification record

On 28 December 2026 UTC the verifier ran with Python 3.12.14 and three workers in a prepared Lean and Mathlib 4.24.0 environment. The Lean archive and Mathlib source archive matched the recorded digests. The run used Mathlib’s alternate cache for the imported libraries. All three axiom checks passed.

| Replay | Modules | Declarations | Theorem declarations |
| --- | ---: | ---: | ---: |
| Complex plane | 47 | 753 | 616 |
| Including the real plane | 48 | 763 | 625 |

The second row includes the first. The two counts overlap.

The build trusts the installed Lean toolchain and imported libraries. Replay uses Lean’s own kernel again. It does not independently implement the kernel, rebuild all library proofs or check the correspondence of the paper to the formal statements.

## 4. Rebuild the paper

With a full TeX Live installation, run pdfLaTeX twice in a working copy. The fixed build date helps reproduce the PDF. Tool and font versions can affect the bytes.

```sh
export TZ=UTC SOURCE_DATE_EPOCH=1798416000 FORCE_SOURCE_DATE=1
pdflatex -no-shell-escape -halt-on-error Equilateral.tex
pdflatex -no-shell-escape -halt-on-error Equilateral.tex
```
