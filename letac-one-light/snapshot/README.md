# Letac’s dice problem with one lighter label

**A special case of [Green’s Problem 28](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=16), with a complete Lean 4 proof.** The general conjecture remains open.

> Let $X,Y$ be independent, finitely supported integer-valued random variables. Suppose $X+Y$ is uniform on its support. If at most one point of the support of $X$ has probability strictly below the maximum mass of $X$, then $X$ and $Y$ are both uniform on their respective supports.

For example, a die on $0,2,7,9,20$ with probabilities proportional to $(1,1,a,1,1)$, where $0<a<1$, cannot have a uniform sum with any independent finite integer die. The theorem allows any number and arrangement of maximum labels, with arbitrary gaps on both sides.

## Polynomial formulation

Let $U$ be a finite nonempty subset of the nonnegative integers, let $t$ be a nonnegative integer outside $U$, and suppose $0<a<1$. There is no nonzero real polynomial $B$ with nonnegative coefficients for which every coefficient of

$$
 \left(\sum_{i\in U} z^i+a z^t\right)B(z)
$$

is zero or one. The factor $B$ can have arbitrary degree.

## What closes the case

A known structural restriction factors the maximum labels into separated arithmetic progressions. Comparing two groups of coefficients near the farther endpoint forces the first progression to have length two. From the nearer endpoint, three adjacent coefficient bounds then force $(1-3a)^2\le 0$. Integrality excludes the remaining value $a=1/3$.

* The [proof guide](Proof.md) explains the reduction and the two endpoint arguments. See [FirstReturn](notes/FirstReturn.md), [BinarySquare](notes/BinarySquare.md) and [BinaryShort](notes/BinaryShort.md) for the detailed coefficient calculations.
* The [final theorems](Letac/OneLight.lean) include the probability and polynomial formulations. The [expanded statements](scripts/Signatures.lean) spell out the hypotheses using finite sets, sums, real-valued functions and polynomials.
* As a corollary, in any counterexample each die must have at least two lighter labels. The same holds in every nonempty part of its support whose sums with the other die are disjoint from the sums using the remaining labels.

## Verification

With Git, Bash and [elan](https://github.com/leanprover/elan) installed, run from the project root

```bash
bash scripts/deps.sh
bash scripts/check.sh
lake env leanchecker -v Letac
```

The toolchain is Lean 4.37.1. The manifest pins mathlib and its dependencies. The check builds the project, checks seven final declarations and two expanded statements, and audits the axioms of every declaration in the project. The only dependencies on axioms found were `propext`, `Classical.choice` and `Quot.sound`. The last command replays the project modules in the kernel relative to their imports. No external solver certificates are required.

## Prior work and scope

* [twinheterodox](https://hexagonmath.org/2612.03716) and the [accompanying Lean files](https://github.com/twinheterodox/combinatorics-and-probability/tree/7520f4de1644b031ab164fe6f3b81a6daf8699f5/letac-one-lighter-label/lean) give symmetry, the single-progression exclusion and other necessary conditions. See also the [trinomial case](https://hexagonmath.org/pdf/2611.00674v3).
* [DingTom23](https://github.com/DingTom23/WasteToken-Ai4Math/blob/0cdb197496/Letac-Gap/General/SecondLayer.md) treats the second layer and proves $a<1/2$. [DevSingh05](https://github.com/DevSingh05/math/blob/b8d65e1bb304/arxiv-2209.09843/Spacing.md) gives a spacing bound.
* [Cinna Davis and OpenAI Codex](https://github.com/1337isnot1337/solved-conjectures/pull/3135) give the same separated progression factorization. Their [further restrictions](https://github.com/1337isnot1337/solved-conjectures/pull/3168) and [discussion](https://github.com/1337isnot1337/solved-conjectures/issues/1491#issuecomment-8114514912) leave the unrestricted one-light case open.
* [mh436](https://github.com/mh436/Green28-Research/blob/12d644105ed2/notes/cubic-ratio/proofs/common.md) uses the reduction to components with disjoint sums in a related setting.

The contribution presented here is the complete exclusion of a single lighter label, including arbitrary separated progressions, and its formal proof. Earlier structural steps are proved within this project so that checking does not require trusting any cited argument. No claim of priority is made. The proof and exposition were developed with OpenAI Codex. The exposition is a guide to the formal proof and has not been externally peer reviewed.
