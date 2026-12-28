[All projects](../README.md) · [Share this project](https://github.com/adamtaheri/math/tree/main/renyi-quantization-attainment) · [Original files](snapshot/)

# Attainment in countable Rényi quantization

[Paper](snapshot/attainment.pdf) · [General Lean proof](snapshot/lean/Minimum.lean) · [Gaussian Lean proof](snapshot/lean/Gaussian.lean)

Quantization replaces a point with one of a finite or countably infinite set of representatives. Under a limit on the entropy of the outputs, can any rule actually achieve the lowest possible average error?

Consider deterministic Borel maps in dimension $d\ge 1$ with finite expected $p$th power of Euclidean error, $p>0$. Impose a finite positive Rényi entropy budget in nats per vector, with $1<q<\infty$.

- For every atomless Borel probability distribution, a minimum exists when **$q<1+p/d$**. No moment assumption on the source is needed.
- For a centered spherical Gaussian with covariance $I_d/(2b)$, $b>0$, this condition is also necessary. At equality no rule attains the infimum.

The endpoint depends on the source. Kreitmeier’s scalar uniform interval result includes equality. The [literature notes](snapshot/README.md#context) discuss earlier work on equal infima and related critical exponents. The general theorem makes no assertion at equality and prescribes no output count.

## Check the proofs

From this project folder on Linux with Git, elan, Bash and Python 3.11+, run

```sh
cd snapshot
sha256sum -c SHA256SUMS
lake exe cache get $(cat tools/imports.txt)
lake env bash check.sh
```

[Verification guide and expected output](snapshot/README.md#reproduce-the-formal-checks) · [Kernel replay](snapshot/tools/Kernel.lean)

Research direction and coordination by [@adamtaheri](https://github.com/adamtaheri). AI agents generated the argument, Lean formalization and manuscript. Claude provided an additional AI review. No human verification, peer review or endorsement is claimed. Priority remains provisional.

[Source ZIP · v1.0.0 · 279bdccc](https://github.com/adamtaheri/renyi-quantization-attainment/archive/279bdccc37d264037f33ca9ce944a6a06a1c4bdf.zip) · [Check this snapshot](../SOURCES.md)
