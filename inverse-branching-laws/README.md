[All projects](../README.md) · [Share this project](https://github.com/adamtaheri/math/tree/main/inverse-branching-laws) · [Original files](snapshot/)

# Reconstructing branching laws from extinction

[Paper](snapshot/paper/inverse-laws.pdf) · [Lean proof](snapshot/Inverse20.lean) · [Proof map](snapshot/README.md#proof-map)

Suppose we observe only populations that eventually die out. How many different reproduction rules could produce the same distribution of population counts across generations?

For every $\varepsilon>0$, there is an observed law on 20 labelled types with **exactly 1,114,111 nontrivial inverse offspring-count laws**. Under the observed law, every parent has the same positive probability of dying childless. Otherwise it has two children, with every ordered pair of types possible. Each type’s expected number of children is below both $\varepsilon$ and 1.

Conditioning on eventual extinction must reproduce the observed population path law for every starting type. The count excludes the observed law itself. Reordering siblings adds no possibilities. The common death probability and small mean apply only to the observed law. The example establishes neither an optimal count nor a minimum dimension.

Gwynne and Liu gave earlier multiplicity examples. The proof uses a grid from DannyExperiments and the positive tensor count shared with the [equilibria project](../real-simplex-equilibria/).

## Check the proofs

From this project folder on Linux with Git, elan and Python 3.10+, run

```sh
cd snapshot
sha256sum -c RELEASE-SHA256SUMS
sha256sum -c SHA256SUMS
lake exe cache get
lake env python3 -X utf8 verify.py
```

[Verification guide](snapshot/README.md#reproduce) · [Recorded run](snapshot/verification.log)

Research direction and coordination by [@adamtaheri](https://github.com/adamtaheri). OpenAI Codex agents developed the argument, wrote the Lean proofs and manuscript, and performed verification. Claude reviewed earlier work and identified related research. No human peer review, endorsement or priority is claimed.

[Source ZIP · v1.0.0 · ac7d8114](https://github.com/adamtaheri/inverse-branching-laws/archive/ac7d81146394216445af1ffa6237b3bf7d3d99d1.zip) · [Check this snapshot](../SOURCES.md)
