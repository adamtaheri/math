# Sharp thresholds for the derivatives of a fixed pressure

[@adamtaheri](https://github.com/adamtaheri) · Project direction and coordination

OpenAI Codex generated substantial parts of the mathematical arguments, manuscript and verification code. AI systems also reviewed and revised the work. The proofs are written arguments. No Lean verification or human peer review is claimed.

## Main result

[Read the manuscript](derivatives.pdf) or [open its source](derivatives.tex). A fixed Lipschitz potential on four symbols, with switch cost M = 5, gives an analytic pressure with unbounded curvature. There are fourth-derivative zeros along which the curvature and the magnitude of its logarithmic derivative both diverge. This contradicts the uniform bound in [Ma and Pollicott, Theorem 1.1](https://doi.org/10.1017/etds.2024.9). No nonlattice assumption enters that conclusion.

Within the displayed family, the threshold for Theorem 1.1 is M = 4. For Theorem 1.2 it is M = 5/2. Both endpoints satisfy their respective inequalities. The comparisons with Theorems 1.2 and 4.1 use the nonlattice spectral test on a common Hölder space. On continuous functions with the supremum norm the test has no qualifying examples. Section 1 explains this distinction. The paper gives an exact exponential envelope for each fixed derivative of order at least two. It leaves independent obstructions to realizing arbitrary analytic functions as pressures intact.

## Reproduction

Use Python 3.12 with [mpmath 1.3.0](https://pypi.org/project/mpmath/1.3.0/) and [python-flint 0.8.0](https://pypi.org/project/python-flint/0.8.0/). From the directory containing this file, in a fresh environment with those dependencies, run

```sh
python3 -B replay.py
```

The script checks SHA-256 digests and runs the four diagnostics offline. Assertions must be enabled. The output files record the run on Python 3.12.14. The last printed digits of ball radii may depend on the FLINT build. Compare the asserted inequalities directly if the text differs.

| Script | What it checks |
| --- | --- |
| [word_check.py](checks/word_check.py) | Exact polynomial identity through length nine, including the empty word. Switch weight and the basic cost weight remain independent variables. |
| [words.py](checks/words.py) | At β = 128 log 2 and M = 5, direct enumeration of 349,524 nonempty words agrees with formal division and run concatenation for both initial phases. A six-symbol test counts the centered atom for lengths 1 to 60. |
| [crossings.py](checks/crossings.py) | High-precision Newton and finite-difference comparisons on eleven pairs of surcharges, plus a tilted product example. This diagnostic has no interval guarantees. |
| [enclose.py](checks/enclose.py) | Arb enclosures at three exact decimal test parameters, including a Cauchy tail bound for the infinite table and implicit Taylor coefficients through order four. Section 6 proves the infinite sequence independently. |

The finite checks use a pressure equation derived in Section 2. No finite computation establishes the failure of all possible constants by itself.

## Rebuild

Use pdfLaTeX with the packages listed in the source. In this directory run

```sh
mkdir -p build
for pass in 1 2 3
do
    pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -output-directory=build derivatives.tex
done
```

The distributed PDF used pdfTeX 1.40.26. Fonts and package versions can change the output bytes.
