# Sources and integrity checks

[All projects](README.md) · [SHA-256 manifest](SHA256SUMS)

Each `snapshot/` is the complete file tree of one public Git commit as of 28 December 2026. The files, paths within the project and executable flags match the source tree. The links below download those exact versions. The nine project introductions and collection index are new. This repository starts with a fresh history.

## Check a download

From the root of a fresh checkout or the extracted [collection ZIP](https://github.com/adamtaheri/math/archive/refs/heads/main.zip), use GNU coreutils before building anything.

```sh
sha256sum -c SHA256SUMS
```

The manifest covers every distributed file except itself. The original checksum lists are also included where supplied. For a Git checkout, you can compare the snapshot tree identifiers below with the output of

```sh
for folder in */snapshot
do
  printf '%s  ' "$folder"
  git rev-parse "HEAD:$folder"
done
```

The tree identifies the filenames, contents, subdirectories and Git file modes. The source commit identifies the version in its original repository.

## Project versions

### [Reconstructing branching laws from extinction](inverse-branching-laws/)

**v1.0.0** · 60 files · 49 Lean files · [Original ZIP](https://github.com/adamtaheri/inverse-branching-laws/archive/ac7d81146394216445af1ffa6237b3bf7d3d99d1.zip)

- Commit `ac7d81146394216445af1ffa6237b3bf7d3d99d1`
- Tree `b46b0dd0f8431657de03b887df734592ad43a9b4`

### [Letac’s dice problem with one lighter label](letac-one-light/)

107 files · 96 Lean files · [Original ZIP](https://github.com/adamtaheri/letac-one-light/archive/8aa13cdfa4ce8a4df1f3968dfabd914bc7ca0fb3.zip)

- Commit `8aa13cdfa4ce8a4df1f3968dfabd914bc7ca0fb3`
- Tree `3f79e1d858e8c2d8151f8f8226cc68f862ef7942`

### [A linear bound for highly connected orientations](linear-orientations/)

58 files · 53 Lean files · [Original ZIP](https://github.com/adamtaheri/linear-orientations/archive/9e8a53a3c8561f68840fb9aff98da009ebbc9d19.zip)

- Commit `9e8a53a3c8561f68840fb9aff98da009ebbc9d19`
- Tree `c52d3206a969ba5a3535bc35246392806d15d71b`

### [Equilateral triangles in the plane](planar-equilateral-triangles/)

**v1.0.2** · 60 files · 50 Lean files · [Original ZIP](https://github.com/adamtaheri/planar-equilateral-triangles/archive/6546c306d2b2c8c704c6c24a06a1a564bff43019.zip)

- Commit `6546c306d2b2c8c704c6c24a06a1a564bff43019`
- Tree `f164d5dc1c01aecf219f53ca6dd54168df6e7fcf`

### [The two largest induced even-cycle counts in planar graphs](planar-induced-even-cycles/)

**v4.1.2** · 70 files · 62 Lean files · [Original ZIP](https://github.com/adamtaheri/planar-induced-even-cycles/archive/15a9747731e8281a32651e20a0b42d78a260b345.zip)

- Commit `15a9747731e8281a32651e20a0b42d78a260b345`
- Tree `16941f09ce9473508d2d822b9c6c08f6d2a3d823`

### [Real isolated equilibria under arbitrary transmission](real-simplex-equilibria/)

**v2.0.1** · 31 files · 18 Lean files · [Original ZIP](https://github.com/adamtaheri/real-simplex-equilibria/archive/884b2dcc8c66c1af5788da0e5b0430e577ddaf7b.zip)

- Commit `884b2dcc8c66c1af5788da0e5b0430e577ddaf7b`
- Tree `27a5783a93f8c07a5de053d21db3e64b16d5c2c9`

### [Attainment in countable Rényi quantization](renyi-quantization-attainment/)

**v1.0.0** · 15 files · 3 Lean files · [Original ZIP](https://github.com/adamtaheri/renyi-quantization-attainment/archive/279bdccc37d264037f33ca9ce944a6a06a1c4bdf.zip)

- Commit `279bdccc37d264037f33ca9ce944a6a06a1c4bdf`
- Tree `bf834b12b4e39de4a1078f1b6cc5f0f850aa0973`

### [Cube and simplex faces of simple polytopes](simple-polytope-cube-simplex/)

**v2.0.0** · 24 files · 16 Lean files · [Original ZIP](https://github.com/adamtaheri/simple-polytope-cube-simplex/archive/73261e779d38b9eea28a4f9e639bd31cb9377dd2.zip)

- Commit `73261e779d38b9eea28a4f9e639bd31cb9377dd2`
- Tree `92b35930d4aa2d6d7aed898d46093e1d033d0b1a`

### [Rainbow paths with six edges](six-edge-rainbow-path/)

**v3.1.0** · 63 files · 38 Lean files · [Original ZIP](https://github.com/adamtaheri/six-edge-rainbow-path/archive/7b2ea8e9a4e45e2961c17981208fb7aa6e16b9ad.zip)

- Commit `7b2ea8e9a4e45e2961c17981208fb7aa6e16b9ad`
- Tree `101cb42a80a0dded533ef06558ae297fcf09161c`

## Verification scope

The collection contains 488 original files, including 385 Lean sources. All files were compared with their pinned public Git objects. All 418 entries in the nine original checksum lists matched. The nested Rényi ZIP contains the same 14 files as its enclosing project, excluding the ZIP itself.

These checks establish file identity. They do not replay the proofs or assess technical correctness, historical priority or peer review. Letac’s one-light result is a special case of Green’s Problem 28. No independent replay of that exact public commit is claimed.

Follow each project’s instructions separately. Start the commands on its introduction page in that project’s folder. In the original documentation, “repository root” means the corresponding `snapshot/` directory. Lean versions and dependencies vary by project. The original notes, citations and verification records retain their original scope and dates.
