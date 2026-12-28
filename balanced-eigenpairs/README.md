[All projects](../README.md) · [Share this project](https://github.com/adamtaheri/math/tree/main/balanced-eigenpairs) · [Original files](snapshot/)

# Zero-temperature limits and balanced tropical eigenpairs

[Paper · 12 pages](snapshot/selection.pdf) · [LaTeX](snapshot/selection.tex) · [Checks and rebuild](snapshot/README.md#checks)

As temperature falls, one can track how an eigenfunction changes or how fast rare events become unlikely. The paper relates these two ways of studying the limit.

## Convergence for a fixed potential

For a Hölder potential on a transitive expanding covering of a nonempty compact metric space, three conditions are equivalent as inverse temperature increases.

- The log eigenfunction divided by inverse temperature converges uniformly, even allowing additive constants.
- The equilibrium probabilities satisfy a large deviation principle at that speed.
- The dual eigenprobabilities satisfy a large deviation principle at that speed.

Li and Sun’s Theorem B used the first and third conditions together to deduce the second. The paper proves that each suffices separately. Mengue proved an earlier implication for full shifts. See pages 2–3 for the precise comparison. **The equivalence does not guarantee convergence for a given fixed potential.**

## Realization with varying potentials

The paper characterizes which subactions and dual rates can arise together. Realizing a prescribed balanced pair uses temperature-dependent perturbations converging uniformly to the limiting potential, with a common Hölder exponent and bound. The same distinction applies to the compact connected sets of limits in Theorem 2.

## Finite checks

Use Python 3.9 or later and its standard library. Three scripts test finite balance identities, pairings and phase weights. The proof for compact spaces and the limiting estimates are in the paper.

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
