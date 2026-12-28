# Verification guide

Run commands from a fresh checkout or an extracted source archive. The PDF and all proof files are covered by `SHA256SUMS`.

```sh
sha256sum -c SHA256SUMS
```

## Reproduce the formal proof

The build used Lean 4.37.0 (commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d), Mathlib revision b19a33db3379b26e9dd8e640ee93c4f0548fca0a and its pinned packages. The `lean-toolchain` file selects this Lean release under elan. Put the pinned Lean binaries on PATH, including `leanchecker`. With Git and Lake, use the following commands to fetch only the required public Mathlib modules and their dependencies. If a suitable compiled checkout is already available, set `MATHLIB` to its absolute path and skip this step.

```sh
MATHLIB="$(mktemp -d)/mathlib4"
git clone --filter=blob:none --no-checkout https://github.com/leanprover-community/mathlib4.git "$MATHLIB"
(
  set -e
  cd "$MATHLIB"
  git checkout --detach b19a33db3379b26e9dd8e640ee93c4f0548fca0a
  lake exe cache get Mathlib.Combinatorics.SimpleGraph.DegreeSum Mathlib.Order.Lattice.Nat
)
```

The cache supplies compiled imports. To build dependencies from source instead, replace the cache command with `lake build Mathlib.Combinatorics.SimpleGraph.DegreeSum Mathlib.Order.Lattice.Nat` in the pinned checkout. The project scripts themselves work offline with built imports.

Run the 38 modules in dependency order.

    bash build.sh "$MATHLIB" > actual-lean.out
    diff -u lean.out actual-lean.out

The first line of lean.out records the compiler build and platform. Allow several minutes for a serial build. The project uses the compiled Mathlib modules for Mathlib.Combinatorics.SimpleGraph.DegreeSum and Mathlib.Order.Lattice.Nat and their imports. No dependencies or compiled artifacts are bundled. Neither Python nor C++ is needed for the formal proof.

All 407 finite checks in SpeedProof00.lean through SpeedProof16.lean use decide +kernel. The axiom reports for the final theorems list only propext, Classical.choice and Quot.sound. No native evaluation axiom or unproved mathematical hypothesis is needed. After building, the following optional commands replay the new declarations in each project module against its imports with Lean's own kernel.

    bash replay-lean.sh "$MATHLIB" > actual-replay.out
    diff -u replay-lean.out actual-replay.out

This is a second pass using leanchecker. It uses the same Lean kernel and takes additional time. The optional sharpness example in `Interval.lean` appears last in both scripts.

## Lean proof map

1. Base.lean defines rainbow paths using distinct vertices, consecutive adjacency and distinct colors. Colors in the internal model are symmetric on edges and may be arbitrary on non-edges. Extremal.lean derives the direct formulation on the unordered edge set using optional colors.
2. Reduction.lean proves the minimal-counterexample argument. Seeds.lean reduces the four local restrictions to four initial graphs in the model of Model.lean and SpeedCore.lean.
3. Cover.lean and Extension.lean prove that any realization of a state satisfying the branching criterion gives a realization of some generated child state. Labels may be reused, or a new vertex or color may be named at any step. The soundness argument imposes no finite maximum on degrees or the palette.
4. SpeedCore.lean defines the packed proof checker. Speed.lean proves that a successful check excludes every realization provided the referenced child states have been excluded. SpeedChecked.lean discharges all those references and proves the four seed exclusions. Witness.lean, Verifier.lean, Prover.lean and Sound.lean also give the corresponding soundness argument for an unpacked tree using explicit vertex lists.
5. Blocking.lean and Pair.lean give the local counting lemmas. Charge.lean proves the final discharging inequality. Main.lean combines these steps in Rainbow6.upper and Rainbow6.six_edges. Lower.lean proves the Johnston–Rombach construction on every Fin n. Interval.lean verifies its 7-regular, 64-vertex version with 224 edges and no rainbow seven-edge path, giving the sharp obstruction for average degree thresholds in (6,7].

## Quick certificate audit

A short Python 3.9+ program reads the four plain-text trees directly. It checks the branching criterion, every required extension, path distinctness and complete input consumption. It runs independently of the generation programs.

    python3 audit.py > audit.out
    diff -u generate.out audit.out

## Standalone finite checks

Use GCC with C++17 in a fresh extraction.

    bash check.sh

The script runs three executables and compares each output to its recorded file.

- check.cpp uses sorted batches, degree bounds and set deletion. The 14 seeds produced 95,521 recursive calls, 43,115 degree stops, 1,326 set stops and two immediately forbidden seeds. An earlier run with address and undefined behavior sanitizers also passed.
- replay.cpp walks paths with a hypothetical step. It counts distinct allowable targets and colors separately and takes the smaller bound, treating a side with a fresh label as unbounded. It used 31,627 calls.
- referee/replay.cpp independently reconstructs the first search and reproduces its full per-seed counts. Its source and expected output are included.

## Optional regeneration

The certificates are bundled both as compact text and as kernel-checkable Lean modules. To reproduce the generation, use GCC and Python 3.9 or later in a fresh extraction.

    mkdir generated
    g++ -O3 -std=c++17 compact.cpp -o generated/compact
    (cd generated && ./compact > generated.out)
    diff -u generate.out generated/generated.out
    for f in compact-final?.txt; do cmp "$f" "generated/$f" || exit 1; done
    python3 SpeedGenerate.py --check

The C++ writer prints timing statistics to standard error. The four proof trees total 4,678 internal nodes and 95,072 forbidden-path witnesses. The Python script checks that encoding and splitting these trees regenerates the included 18 Lean modules byte for byte. Without --check it writes those modules.

In compact-final?.txt, each letter encodes a small integer starting at A = 0. A node begins with its number of rows. Zero indicates a path, given by its length in vertices and the vertex labels. A row lists x, the length and entries of its target list, and the length and entries of its color list. Its children follow in increasing target order and then increasing color order, as defined by branches in SpeedCore.lean.

In SpeedProof*.lean each proof part is stored as an integer with the first byte least significant. Bytes 1 through 127 at the start of a node indicate rows, followed by their data. A byte 128+k starts a k-edge path witness with the alternating vertex and color labels stored in a further seven bytes, four bits per label. A zero byte followed by a child index is a reference. Each such reference is checked against the entire state and resolved by a theorem in SpeedChecked.lean. Neither generation program is part of the trusted proof.

## Typeset the manuscript

Use pdfLaTeX with Latin Modern, AMS, geometry, booktabs, xcolor, hyperref and fancyhdr. Run it three times to settle cross-references. This step is independent of proof checking.

```sh
for pass in 1 2 3; do
    pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex || exit 1
done
```

PDF bytes can vary across TeX installations. Check the manifest before regenerating files.
