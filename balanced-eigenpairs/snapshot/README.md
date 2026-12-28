# Zero-temperature limits and balanced tropical eigenpairs

[@adamtaheri](https://github.com/adamtaheri) · Project direction and coordination

OpenAI Codex generated substantial parts of the mathematical arguments, manuscript and verification code. AI systems also reviewed and revised the work. The proofs are written arguments. No Lean formalization or human peer review is claimed.

## Results and scope

[Read the manuscript](selection.pdf) or [open the LaTeX source](selection.tex). Both main theorems appear on page 2.

For a transitive expanding covering of a nonempty compact metric space, take real potentials converging uniformly to a fixed potential with one common Hölder bound and exponent. At speed β, a large deviation principle for either the equilibrium probabilities or the dual eigenprobabilities is equivalent to uniform convergence of the log eigenfunction divided by β, even modulo constants. This applies along any sequence tending to infinite inverse temperature. It gives a separate converse for each condition in [Li and Sun, Theorem B](https://arxiv.org/pdf/2408.10169v3#page=9).

Equation (6) characterizes which normalized subaction and dual rate can arise together. A continuous family of perturbations can realize any balanced pair, or any nonempty compact connected subset of the graph as a joint accumulation set. The limit superior of β times the sup norm of the perturbation can be bounded by half the maximum entropy of a maximizing measure. Section 8 explains why the asymptotic bound can fail as an exact finite-temperature bound.

For a single unperturbed potential the theorem relates the convergence criteria. It leaves open whether the limits exist for that potential. The rate criteria concern logarithmic asymptotics, distinct from ordinary weak convergence.

## Checks

Use Python 3.9 or later with its standard library. From the directory containing this README run

```sh
python3 -B replay.py
```

The command checks SHA-256 digests and compares fresh outputs with the text files in [checks](checks). Keep assertions enabled.

| Script | Finite verification |
| --- | --- |
| [balance.py](checks/balance.py) | Compares direct edges, shortest paths and coboundary-adjusted flux on 150 directed graphs and 2,500 oriented cuts. |
| [pairing.py](checks/pairing.py) | Compares all cuts with minimum rooted tree costs for 404 discrete targets. Checks 108 interpolations using rational upper bounds on growth and 504 endpoint comparisons. |
| [phase.py](checks/phase.py) | Solves the full-alphabet dual system over the rationals for 240 parameter choices in Section 8. Checks the phase mass ratios, the right eigenvector and stationarity of the normalized kernel. |

The scripts illustrate finite instances. The extension to compact sets, limiting arguments, variational estimates and sharp universal bound rely on the mathematical proofs.

## Rebuild

With a TeX installation including pdfLaTeX and the packages in the source, run the following from this directory. The output goes to a separate build directory to preserve the distributed files.

```sh
mkdir -p build
for pass in 1 2 3
do
    pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -output-directory=build selection.tex
done
```

The supplied PDF was built using pdfTeX 1.40.26. Package and font versions can change the binary output.
