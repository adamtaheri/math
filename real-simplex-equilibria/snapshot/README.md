# Real isolated equilibria under arbitrary transmission

**Research direction and coordination · [@adamtaheri](https://github.com/adamtaheri)**

OpenAI Codex agents developed the mathematical arguments, wrote the Lean formalization and drafted the manuscript.

Version 2.0.1 adds visible contributor credit and updates the PDF author field. The mathematical statements, proofs, Lean sources and checks are unchanged from [v2.0.0](https://github.com/adamtaheri/real-simplex-equilibria/releases/tag/v2.0.0).

[Proof and scope of the results](report.pdf) · [Attribution and qualifications](attribution.pdf) · [Lean endpoints](Endpoints.txt) · [Version 2.0.1](https://github.com/adamtaheri/real-simplex-equilibria/releases/tag/v2.0.1)

**One extra type removes selection.** On a finite nonempty set of types, take strictly positive fitness and strictly positive column-stochastic transmission, both symmetric in the parents. A strictly positive symmetric quadratic stochastic operator on one more type realizes the entire real simplex fixed set up to bijection. This includes infinite fixed sets. See [the general transfer](Transmission/Lift.lean) and page 5 of the report.

**Prescribed damping.** Fix any $1/2 < \alpha < 1$ before choosing the dimension. For integers $k \ge 1$, $m \ge 2$, put

$$D = k(m+2)+2, \qquad C = 2(m\,2^{m-1})^k + 2^{km}-1.$$

The formalized examples have exactly $C$ equilibria in each row. Every stochastic solution is interior and isolated in the closed real simplex.

| Model | Number of types or states | Example with $k=1$, $m=16$ |
| --- | ---: | ---: |
| Arbitrary transmission and selection | $D$ | 1,114,111 on 20 types |
| All fitnesses one | $D+1$ | 1,114,111 on 21 types |
| Order-three multilinear PageRank | $D+2$ | 1,114,111 on 22 states |

For PageRank, **both** the strictly positive, parent-symmetric stochastic tensor and the interior teleportation vector may depend on $\alpha,k,m$. We make no uniform-teleportation claim for this family. Repeating blocks with $m=24$ yields exponential excess over base two. Splitting types fills the dimension gaps. Pages 6–7 derive the asymptotic consequence, distinguish exact counts from lower bounds and treat the endpoints. The direct PageRank refinement on $D+1$ states is a written proof outside the formalization.

## Interpretation and credit

The 20-type count exceeds $2^{20}-1$ by 65,536. This contradicts the **real-simplex interpretation** of [Altenberg’s Theorem 3 in the preprint](https://arxiv.org/pdf/0910.1892v4). The excess comes from real points lying on positive-dimensional complex sets. Complex-isolation and generic bounds survive. Recombination alone remains a separate question. We could not check the complete journal printing or the exact original wording in Lyubich (1992), §8.1.

The positive tensor and count come from earlier branching-process work reproduced in the [RealBound modules](RealBound.lean). [DannyExperiments](https://doi.org/10.5281/zenodo.21875290) supplied the grid and block amplification ideas. See pages 8–10 for sources and scope.

Earlier formulas of [Shmalo](https://github.com/yspennstate/qso-regularity-threshold/blob/f2d90ad367fe76ca620b33fe11b3bbe06444d9f4/paper/main.tex#L378-L431) and [Emrem](https://hexagonmath.org/pdf/2612.08967v1#page=4) already imply ordinary multiplicity at prescribed damping. At $\alpha=15/16$ the ancillary three-state stationary map is exactly the swapped sign rule with eight symbols after pooling six neutral symbols, also the mean-field update of [Crokidakis](https://arxiv.org/pdf/1404.4356) at $q=1/3,g=3/4$. This identity concerns the chosen parameter. The full damping families differ. The signed residual yields the rank obstruction directly. The application to [Bucci and Poloni, Remark 1](https://onlinelibrary.wiley.com/doi/full/10.1002/nla.2432) and [its Lean check](Transmission/Rank.lean) leave their conditional theorem intact.

**AI contributions.** Under human direction, OpenAI Codex agents developed and wrote the arguments, implemented the Lean formalization and checked its correspondence with the written proof. A separate agent wrote the verification driver and replayed the declarations. Claude suggested applying the positive tensor construction to Altenberg’s model. This is an AI-assisted research preprint. No external peer review or priority is claimed.

## Verify the source

Use Linux, Git, Bash 4+, Python 3.10+, elan and sufficient disk space for Mathlib. Extract the versioned source archive or check out tag `v2.0.1`. From the project root run

```sh
sha256sum -c SHA256SUMS
lake exe cache get
bash verify-all.sh
```

The initial setup downloads the public dependencies. If needed, `USE_FRO_CACHE=1 lake exe cache get` selects Mathlib’s alternate cache. The script compiles all 17 proof modules into a temporary directory with warnings fatal, prints the 18 endpoint types and their axioms and replays all local declarations into a fresh Mathlib environment. A default Lake build alone may omit modules.

The [recorded replay](audit/independent-v2.log) uses a placeholder for the temporary directory name. It used Lean 4.24.0 and Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` with local copies of the manifest-pinned public dependencies. It checked 454 distinct declarations from 455 entries, including 349 theorem entries. One generated equation was repeated identically. The only transitive axioms were `propext`, `Classical.choice` and `Quot.sound`. The verifier trusts the same Lean kernel and the external Mathlib cache. The written extensions are listed separately on page 9.

The editable sources are [report.tex](report.tex) and [attribution.tex](attribution.tex). Compile each twice with pdfLaTeX.

## Archive correspondence

The public PDFs retain the frozen mathematical results, replace internal links and add public attribution and AI disclosure. Two Lean source comments referring to earlier files were edited for release. All proof statements and bodies are unchanged. The verifier was rerun on the released sources. Use [SHA256SUMS](SHA256SUMS) for this public distribution.

Original archived SHA-256 digests, provided for version identification only

| Frozen input | SHA-256 |
| --- | --- |
| Proof report | `3dfab7ff73a6f25462929738d0981cf295a9b26d24c9cfe371236d73a5643894` |
| Attribution note | `10dece0f082be1d28ab915b4ac145411457dba91bdde676259ea2c2144052cf5` |
| Lean archive | `fd15cfa558ac37fe1cbf736a36b84f514f5319615bd309496f683b19dae85a2f` |
