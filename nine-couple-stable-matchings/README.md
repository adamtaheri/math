[All projects](../README.md) · [Share this project](https://github.com/adamtaheri/math/tree/main/nine-couple-stable-matchings) · [Original files](snapshot/)

# The maximum number of stable matchings for nine couples

[Adam Taheri](https://orcid.org/0009-0004-2039-7655) · 30 December 2026 · [Zenodo · 10.5281/zenodo.25774326](https://doi.org/10.5281/zenodo.25774326)

[Paper · 11 pages](snapshot/M9-Taheri.pdf) · [LaTeX](snapshot/main.tex) · [Reproduction instructions](snapshot/reproduce/README.md) · [Lean proof map](snapshot/reproduce/CHECKS.md)

Nine men and nine women each rank everyone on the other side, with no ties. A perfect matching is stable if no two people prefer each other to their assigned partners. How many different stable matchings can the same preferences support?

**The maximum is 420.** Tohid Atashbar gave a [profile attaining 420](snapshot/reproduce/M9-complete/inputs/cert_n9_420.txt). The upper bound rules out 421 by combining a mathematical reduction with an exhaustive computation. Lean checks the lower bound and parts of the reduction. The full numerical search remains outside the Lean kernel.

## Reproduce the checks

From this project folder, with GNU coreutils, Bash and Python 3.12, verify the supplement and check the recorded calculations.

```sh
cd snapshot/reproduce
sha256sum --quiet -c SHA256SUMS
bash run.sh records
```

The records check recounts the stable matchings in the example and checks the saved results. For the Lean 4.33.1 replay, the small certificate example and the complete search, follow the [toolchain and resource instructions](snapshot/reproduce/README.md). On a fresh copy, the full command from `snapshot/reproduce/` is `WORKERS=4 bash run.sh full`.

## Citation and rights

Use the [version DOI](https://doi.org/10.5281/zenodo.25774326) for the paper and the exact release archives. See the [citation metadata](snapshot/reproduce/CITATION.cff) and [snapshot checksums](../SOURCES.md#stable-matchings).

CC BY 4.0 covers the original paper, documentation and data. MIT covers original software, configuration and Lean proofs. The [license scopes](snapshot/reproduce/LICENSE.md) preserve [Atashbar’s CC BY 4.0 attribution](snapshot/reproduce/THIRD_PARTY.md) for the example and its re-encodings.

Under the author's direction, AI systems were used to develop the mathematical proof, perform the computations, verify the results and prepare the manuscript.
