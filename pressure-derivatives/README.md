[All projects](../README.md) · [Share this project](https://github.com/adamtaheri/math/tree/main/pressure-derivatives) · [Original files](snapshot/)

# Sharp thresholds for the derivatives of a fixed pressure

[Paper · 8 pages](snapshot/derivatives.pdf) · [LaTeX](snapshot/derivatives.tex) · [Checks and rebuild](snapshot/README.md#reproduction)

A single model on four symbols gives a counterexample to [Ma and Pollicott, Theorem 1.1](https://doi.org/10.1017/etds.2024.9) under its published hypotheses. The rule assigning costs to symbol sequences stays fixed as temperature changes. The pressure is analytic, yet the transitions become so sharp that no single constant can satisfy the stated derivative bound at every inverse temperature.

## Where the bounds apply

For the paper’s family of Lipschitz potentials, Theorem 1.1’s inequality holds exactly when the switch cost is at most 4. At cost 5, the paper exhibits an infinite sequence of zeros of the fourth derivative along which both the curvature and the magnitude of its logarithmic derivative diverge.

The comparisons with **Theorems 1.2 and 4.1** use the nonlattice spectral test on a common Hölder space. On that reading, the threshold for Theorem 1.2 is 5/2 and the example also contradicts Theorem 4.1 above that threshold. Section 1 explains why the test on continuous functions with the supremum norm admits no examples. Independent obstructions of Kucherenko and Quas to realizing arbitrary functions as pressures remain intact.

## Finite checks

Use Python 3.12 with mpmath 1.3.0 and python-flint 0.8.0. The four checks cover word counts, polynomial identities, numerical comparisons and interval enclosures. The proof in Section 6 supplies the infinite sequence. The computations alone cannot rule out all constants.

Run from this project folder with assertions enabled.

```sh
cd snapshot
sha256sum -c SHA256SUMS
python3 -B replay.py
```

The [replay script](snapshot/replay.py) checks the [manifest](snapshot/SHA256SUMS) and compares fresh results with the [recorded outputs](snapshot/checks/).

## Contributions and review

Research direction and coordination by [@adamtaheri](https://github.com/adamtaheri). OpenAI Codex generated substantial parts of the mathematical arguments, manuscript and verification code. AI systems reviewed and revised the work.

This is a written research preprint. The finite checks do not verify the full proof. No Lean verification, human peer review, endorsement or priority is claimed.

[Source and integrity record](../SOURCES.md#dynamics-preprints)
