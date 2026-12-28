[All projects](../README.md) · [Share this project](https://github.com/adamtaheri/math/tree/main/linear-orientations) · [Original files](snapshot/)

# A linear bound for highly connected orientations

[Paper (PDF)](snapshot/linear-orientations-note.pdf) · [Lean statements](snapshot/lean/Statements.lean) · [Verification](snapshot/README.md#lean)

Can every road in a network become a one-way street while keeping every location reachable from every other, even after some junctions close? The paper gives a sufficient condition on the original network.

## Two bounds for finite simple graphs

* **Orienting edges.** For $c \ge 2$, every $(42c-35)$-connected graph has a strongly $c$-connected orientation. If fewer than $c$ vertices are deleted, each remaining vertex can still reach every other by following the arrows.
* **Packing subgraphs.** For $c,\ell \ge 1$ and $k > (15c-12)\ell$, every $k$-connected graph contains $\ell$ edge-disjoint $c$-connected spanning subgraphs.

Connectivity here means vertex connectivity. The bounds are sufficient and need not be sharp. The [six-page draft](snapshot/linear-orientations-note.pdf) credits the orientation method of Garamvölgyi, Jordán, Király and Villányi and compares both bounds with earlier work, including stronger packing bounds of Bai, Bang-Jensen and Yan for $2 \le c \le 13$.

## Check the proofs

With Git and elan installed, run from this project folder. The [Lake configuration](snapshot/lean/lakefile.toml) and [toolchain](snapshot/lean/lean-toolchain) select Mathlib and Lean 4.38.0-rc2.

```bash
cd snapshot/lean
lake exe cache get
lake build
```

The two results are [`Statements.orientation`](snapshot/lean/Statements.lean#L32) and [`Statements.packing`](snapshot/lean/Statements.lean#L83). The build includes an [axiom audit](snapshot/lean/Checks.lean).

Research direction and coordination by [@adamtaheri](https://github.com/adamtaheri). The [original README](snapshot/README.md) credits an AI system with finding the proofs and writing the note and Lean files. The note is a draft. No priority or human peer review is claimed.

[Source ZIP · 9e8a53a3](https://github.com/adamtaheri/linear-orientations/archive/9e8a53a3c8561f68840fb9aff98da009ebbc9d19.zip) · [Check this snapshot](../SOURCES.md)
