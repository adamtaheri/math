[All projects](../README.md) · [Share this project](https://github.com/adamtaheri/math/tree/main/real-simplex-equilibria) · [Original files](snapshot/)

# Real isolated equilibria under arbitrary transmission

[Paper](snapshot/report.pdf) · [Lean proof](snapshot/Transmission.lean) · [Attribution and qualifications](snapshot/attribution.pdf)

How many different mixtures of types can reproduce their own proportions in the next generation? One model with just **20 types** has exactly **1,114,111** such mixtures. Every type occurs in each equilibrium, and each equilibrium is isolated in the closed real simplex.

The construction uses strictly positive fitness and stochastic transmission, both symmetric in the parents. [Adding one type](snapshot/Transmission/Lift.lean) lets the model assign equal fitness to all types while preserving the entire fixed set up to bijection.

For any prescribed damping strictly between ½ and 1, a [22-state multilinear PageRank example](snapshot/Transmission/Results.lean) achieves the same count. The tensor and teleportation vector can depend on the damping.

The count exceeds $2^{20}-1$ by 65,536. This contradicts the real-simplex interpretation of Theorem 3 in Altenberg’s preprint. Generic bounds and bounds for isolated complex solutions remain intact. The construction uses a tensor from the [branching-process work](../inverse-branching-laws/) and grid and block ideas from DannyExperiments. Earlier formulas of Shmalo and Emrem already imply multiplicity at prescribed damping. See [the comparison and its limits](snapshot/README.md#interpretation-and-credit).

## Check the proofs

From this project folder on Linux with Git, elan, Bash 4+ and Python 3.10+, run

```sh
cd snapshot
sha256sum -c SHA256SUMS
lake exe cache get
bash verify-all.sh
```

[Verification guide](snapshot/README.md#verify-the-source) · [Recorded replay](snapshot/audit/independent-v2.log)

Research direction and coordination by [@adamtaheri](https://github.com/adamtaheri). OpenAI Codex agents developed the arguments, wrote the Lean proofs and manuscript, and performed verification. Claude suggested the application to Altenberg’s model. No peer review or priority is claimed.

[Source ZIP · v2.0.1 · 884b2dcc](https://github.com/adamtaheri/real-simplex-equilibria/archive/884b2dcc8c66c1af5788da0e5b0430e577ddaf7b.zip) · [Check this snapshot](../SOURCES.md)
