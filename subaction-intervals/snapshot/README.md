# Prescribing zero-temperature subaction limits with two maximizing fixed points

[@adamtaheri](https://github.com/adamtaheri) · Project direction and coordination

[Read the paper](intervals.pdf) · [LaTeX source](intervals.tex)

For a fixed Lipschitz potential on a one-sided full shift, let vβ be the log ratio of the Ruelle eigenfunction at the two maximizing fixed points divided by inverse temperature β. For any switch cost M > 2, a six-symbol model realizes each nonempty closed interval in [−(M−2), M−2] as the cluster set of vβ. The potential depends on the interval, then stays fixed as β varies. The sharp range and alphabet-size obstruction concern only the marker model of §2.

**For a direct example, see §7.** On ten symbols with M = 7 and marker costs (1, 1, 3, 1) per phase, the equilibrium law converges weakly to one point mass. The log probability of the other phase's zero letter divided by β has cluster set [−8, −2]. No large deviation principle at speed β can hold because this cylinder is both open and closed. Theorem 2 gives a four-symbol example of failure of selection, and §5 treats arbitrary intervals on six symbols by recursive minimization.

## Reproducing the checks

Use Python 3.9 or newer with mpmath 1.3.0 installed. From this directory run

```sh
python3 -B replay.py
```

This offline command verifies the SHA-256 file manifest, runs three scripts with assertions enabled and compares their outputs to the text files in `checks/`. The scripts can also run separately.

- `markers.py` compares the ten-symbol formula with 111,110 words through length five. It also tests the square in §7 at 405 rational inputs.
- `blocks.py` tests the nine-distance block polynomial, the signed-moment identity and independent six-letter cost counts through length six.
- `transfer.py` compares a transfer matrix with the renewal formulas for four-, six- and ten-symbol potentials in which surcharges are truncated to distance four. It checks the pressure equation and ratios of phase probabilities, dual weights and eigenfunction values. These floating-point comparisons use 100 decimal digits without certified interval bounds. It also checks an exact rational error bound described below.

For the four-symbol table in §4, take j ≥ 3 and β = L_j u with u equal to log(3/2) or log(5/2). The error in replacing p₁ by zero is at most 4β exp(−β), since p₁ ≤ exp(−β), c_n ≤ 2·2^(−n) on the disjoint nonzero entries, and the sum of n·2^(−n) is 2. Thus it is at most 8/β, with β > 2·32768/5. Earlier saturation errors, including the first isolated term, are at most 2j·(2/3)^(2^(2^j)), decreasing for j ≥ 3. Later terms cost at most 4L_j/L_(j+1) ≤ 4/65536. Their combined bound is below 1/1000, preserving the opposite signs of 1−2 exp(−u). The last assertions in `transfer.py` check the resulting rational inequalities.

The paper's proofs supply the infinite-scale arguments. No finite-range simulation can verify those limits. OpenAI Codex generated substantial parts of the mathematical arguments, manuscript and verification code. AI systems also reviewed and revised the work. No Lean formalization or human peer review is claimed.

## Rebuilding the PDF

Use a separate working copy and a TeX Live installation with the packages listed in `intervals.tex`. Run pdfLaTeX three times to resolve references. The PDF checksum in the manifest identifies the distributed file and can vary with TeX versions and build settings.

```sh
for pass in 1 2 3
do
  SOURCE_DATE_EPOCH=1798416000 FORCE_SOURCE_DATE=1 pdflatex -no-shell-escape -halt-on-error intervals.tex
done
```
