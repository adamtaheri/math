[All projects](../README.md) · [Share this project](https://github.com/adamtaheri/math/tree/main/subaction-intervals) · [Original files](snapshot/)

# Prescribing zero-temperature subaction limits

[Paper · 10 pages](snapshot/intervals.pdf) · [LaTeX](snapshot/intervals.tex) · [Checks and rebuild](snapshot/README.md#reproducing-the-checks)

As a system cools, a quantity comparing two favored states can approach a whole interval of values. Choose an interval first. The paper constructs one potential for that interval and then keeps it fixed as the temperature varies.

## Which intervals occur

For any switch cost $M>2$, a six-symbol full shift realizes every nonempty closed interval in $[-(M-2),M-2]$ as the set of subsequential limits. The quantity is the log ratio of the Ruelle eigenfunction at two maximizing fixed points divided by inverse temperature. The sharp range and the need for six symbols to realize **all** intervals concern only the common-cost marker model in Section 2.

In Section 7, a ten-symbol example has equilibrium probabilities that converge weakly to a point mass. Yet one letter’s scaled log probability has limit set $[-8,-2]$, ruling out a large deviation principle at that speed.

Bissacot, Garibaldi and Thieullen previously exhibited the reverse separation for the normalized log eigenfunction. It can converge while the equilibrium probabilities fail to converge weakly. See the comparison on page 2 and reference 8.

## Finite checks

Use Python 3.9 or later with mpmath 1.3.0. Three checks compare word counts, block identities and finite transfer matrices. The numerical matrix comparisons use high precision without certified interval bounds. The limiting arguments are in the paper.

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
