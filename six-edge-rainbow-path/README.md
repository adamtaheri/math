[All projects](../README.md) · [Share this project](https://github.com/adamtaheri/math/tree/main/six-edge-rainbow-path) · [Original files](snapshot/)

# Rainbow paths with six edges

[Paper (PDF)](snapshot/paper.pdf) · [Lean theorem](snapshot/Extremal.lean) · [Verification](snapshot/VERIFY.md)

Color the edges of a graph so that edges meeting at a vertex always have different colors. How many edges force a path whose colors never repeat?

Every finite simple graph on $n$ vertices with **more than $3n$ edges** contains such a path through seven distinct vertices under every proper edge coloring. The palette can be arbitrarily large. This gives the six-edge case of Halfpap’s conjectured upper bound.

Halfpap proved the five-edge upper bound. [Earlier results](snapshot/README.md#earlier-work-and-sharpness) cover hypercube subgraphs and a regular case. Lean checks the finite exclusions and Johnston and Rombach’s lower construction, giving equality for multiples of 32. The paper also derives equality for multiples of 16 from a known zero-sum construction. That stronger lower bound is outside the Lean proof.

## Check the result

Use Lean 4.37.0 with its binaries on `PATH`. Set `MATHLIB` to the absolute path of the [pinned, compiled Mathlib checkout](snapshot/VERIFY.md#reproduce-the-formal-proof). Run these commands from this project folder.

```sh
cd snapshot
sha256sum -c SHA256SUMS
bash build.sh "$MATHLIB" > actual-lean.out
diff -u lean.out actual-lean.out
```

Research direction and coordination by [@adamtaheri](https://github.com/adamtaheri). AI agents developed the argument, searches, Lean formalization and manuscript, and performed computational checks and review. Priority remains provisional. No human peer review is claimed.

[Source ZIP · v3.1.0 · 7b2ea8e9](https://github.com/adamtaheri/six-edge-rainbow-path/archive/7b2ea8e9a4e45e2961c17981208fb7aa6e16b9ad.zip) · [Check this snapshot](../SOURCES.md)
