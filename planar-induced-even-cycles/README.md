[All projects](../README.md) · [Share this project](https://github.com/adamtaheri/math/tree/main/planar-induced-even-cycles) · [Original files](snapshot/)

# The two largest induced even-cycle counts in planar graphs

[Paper (PDF)](snapshot/paper/SaveryEven.pdf) · [Lean theorem](snapshot/proof/PlanarTopTwo.lean) · [Verification](snapshot/VERIFY.md)

A cycle is induced if its vertices have no extra edges between them. How many such cycles can a planar graph contain, and which graphs come closest to the maximum?

Fix $k \ge 3$ and count each vertex set inducing a cycle of length $2k$ once. For sufficiently large $n$ depending on $k$, split $n-k$ into $k$ positive integers differing by at most one. Let $B$ be their product and $D$ the product of the smallest $k-2$ parts.

Among simple planar graphs on $n$ vertices, **the maximum is $B$ and the next distinct count is $B-D$**. The paper classifies all ties at both counts. The result covers fixed even lengths starting at six.

Savery established the six-cycle maximum and its equality cases. The argument uses stability results and adapts substantial parts of the counting argument of Lou, Song, Yan and Zhou. See the [prior work](snapshot/README.md#prior-work-and-scope).

## Check the result

Lean states planarity as the exclusion of $K_5$ and $K_{3,3}$ minors. The link to crossing-free drawings uses Wagner’s theorem outside Lean. With Lean 4.37.1 and Python 3.10 or later, run these commands from this project folder.

```sh
cd snapshot
sha256sum -c SHA256SUMS
python3 -I replay.py --fresh
```

Research direction and coordination by [@adamtaheri](https://github.com/adamtaheri). AI agents developed the argument, wrote the Lean proof and manuscript, and ran computational checks. Priority remains unresolved. No human peer review is claimed.

[Source ZIP · v4.1.2 · 15a97477](https://github.com/adamtaheri/planar-induced-even-cycles/archive/15a9747731e8281a32651e20a0b42d78a260b345.zip) · [Check this snapshot](../SOURCES.md)
