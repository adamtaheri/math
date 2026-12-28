[All projects](../README.md) · [Share this project](https://github.com/adamtaheri/math/tree/main/letac-one-light) · [Original files](snapshot/)

# Letac’s dice problem with one lighter label

[Proof guide](snapshot/Proof.md) · [Lean theorems](snapshot/Letac/OneLight.lean) · [Verification](snapshot/README.md#verification)

Two independent dice give every possible sum the same chance. Must each die give all its labels equal chances? The answer is yes if at most one label on the first die is less likely than its most likely label.

## Scope and prior work

The dice represent independent integer-valued random variables with finite supports. Gaps in either support are allowed, and the second die can have any probabilities. Two labels with the same lower probability count separately. **[Green’s Problem 28](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=16) remains open in general.**

[Singh’s December 20 note](https://isitsolved.com/journal/75fa8f3886d0) claims the five-label subcase and a spacing bound. [Davis and OpenAI Codex](https://github.com/1337isnot1337/solved-conjectures/pull/3135) give the separated progression factorization, and [their supplement](https://github.com/1337isnot1337/solved-conjectures/pull/3168) gives additional partial restrictions. The [original discussion](snapshot/README.md#prior-work-and-scope) credits further work on symmetry, single progressions and other necessary conditions.

## Check the proof

The [final Lean file](snapshot/Letac/OneLight.lean) contains `Letac.FinitePMF.Independent.uniform_of_at_most_one` and the polynomial formulation. See also the [expanded statements](snapshot/scripts/Signatures.lean) and [axiom audit](snapshot/scripts/Audit.lean).

With Git, Bash 4 or later and elan installed, run from this project folder. The [toolchain](snapshot/lean-toolchain) selects Lean 4.37.1 and the [manifest](snapshot/lake-manifest.json) pins dependencies.

```bash
cd snapshot
bash scripts/deps.sh
bash scripts/check.sh
lake env leanchecker -v Letac
```

The reported Lean checks do not include an independent replay of this exact public commit. No priority or human peer review is claimed.

Research direction and coordination by [@adamtaheri](https://github.com/adamtaheri). The [original README](snapshot/README.md) credits OpenAI Codex with helping develop the proof and exposition.

[Source ZIP · 8aa13cdf](https://github.com/adamtaheri/letac-one-light/archive/8aa13cdfa4ce8a4df1f3968dfabd914bc7ca0fb3.zip) · [Check this snapshot](../SOURCES.md)
