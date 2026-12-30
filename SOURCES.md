# Sources and integrity checks

[All projects](README.md) · [SHA-256 manifest](SHA256SUMS)

The nine original projects each preserve a public Git tree. The three [dynamics preprints](#dynamics-preprints) each preserve the files from a separate source package. The [stable matchings project](#stable-matchings) preserves the published PDF and expanded Zenodo supplement and paper source. Every project includes its own introduction and a `snapshot/` directory containing the original files, relative paths and executable flags.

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

The tree identifies the filenames, contents, subdirectories and Git file modes. Where a project came from a public repository, the source commit identifies that version.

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

## Dynamics preprints

The three snapshots below contain the complete contents of the 28 December 2026 source packages inside their top-level directories. Each input ZIP digest identifies the original package. Use the local file manifests to check the extracted copies. The ZIPs themselves are not part of the collection.

### [Sharp thresholds for the derivatives of a fixed pressure](pressure-derivatives/)

13 files · [Paper](pressure-derivatives/snapshot/derivatives.pdf) · [Source manifest](pressure-derivatives/snapshot/SHA256SUMS) · [Reproduction instructions](pressure-derivatives/snapshot/README.md)

- Input ZIP SHA-256 `4270b03aff45380879d09b0e0680e26d51ea6b31497577cfac7f7e0bea39f393`
- Tree `6a4ac30a11c788e62bf2013c9e80d5f9ab390a05`

### [Prescribing zero-temperature subaction limits](subaction-intervals/)

11 files · [Paper](subaction-intervals/snapshot/intervals.pdf) · [Source manifest](subaction-intervals/snapshot/SHA256SUMS) · [Reproduction instructions](subaction-intervals/snapshot/README.md)

- Input ZIP SHA-256 `6b18ae4d0254851e706549023e12f419d2fbe9e81cb48037b983c6ad249f76fe`
- Tree `33171cdd5b2f3808e033142f3245d187b53a2dce`

### [Zero-temperature limits and balanced tropical eigenpairs](balanced-eigenpairs/)

11 files · [Paper](balanced-eigenpairs/snapshot/selection.pdf) · [Source manifest](balanced-eigenpairs/snapshot/SHA256SUMS) · [Reproduction instructions](balanced-eigenpairs/snapshot/README.md)

- Input ZIP SHA-256 `61c7b9bb11cea51a0cffea094be76e95fab304c544091be8ef1c0e521c98ed88`
- Tree `c2b25d361788b3363b0ce25c2f6fad673093a8ec`

## Stable matchings

### [The maximum number of stable matchings for nine couples](nine-couple-stable-matchings/)

**v1.0.0** · 280 files · 45 Lean files · [Zenodo · 10.5281/zenodo.25774326](https://doi.org/10.5281/zenodo.25774326) · [Supplement manifest](nine-couple-stable-matchings/snapshot/reproduce/SHA256SUMS)

The snapshot contains the published PDF and the files from the paper source and reproduction ZIPs. Expanding the combined ZIP gives the same source files. The exact archives are available on Zenodo.

- Tree `379116dbc3502ec08f2ce758d573885aaf44ceb2`
- M9-Taheri.pdf SHA-256 `394f71e7f492753d827b7c2432ddd1e55d5f015b3960b947e0eb8d7be1b65a11`
- M9-source.zip SHA-256 `d08d2ac46abf65cac312d0779db8ae44ad13e6fe1e6b1f8de6f49c431153b898`
- M9-reproduction.zip SHA-256 `c9a1c6852dbf1efa28eb2f16ed085b4627dd5276da790fa633b8386520f4caf9`
- M9-Hexagon.zip SHA-256 `37e0be4501374b0a773c49f5a77e5c3fc419018a0fe817bfbe622690cb37e5a5`

## Verification scope

The nine original snapshots contain 488 files, including 385 Lean sources. They match the original Git trees. All 418 entries in the nine original checksum lists matched. The nested Rényi ZIP contains the same 14 files as its enclosing project, excluding the ZIP itself. Letac’s one-light result is a special case of Green’s Problem 28. No independent replay of that exact public commit is claimed.

The three dynamics snapshots contain 35 files. All 32 entries in their three checksum lists matched. On 28 December 2026, all ten finite checks reproduced the supplied outputs on Python 3.12.14 with mpmath 1.3.0 and python-flint 0.8.0 where required. The three papers present written proofs with AI review. The computations test finite cases and do not establish the limiting arguments. No Lean verification of these three preprints, human peer review or priority is claimed.

For nine couples, the [reproduction guide](nine-couple-stable-matchings/snapshot/reproduce/README.md) distinguishes the recorded checks, Lean replay and full numerical search. Lean verifies the lower bound and several reductions. The upper bound depends on the computer-assisted exhaustion.

Follow each project’s instructions separately. Start the commands on its introduction page in that project’s folder. In the original documentation, “repository root” means the corresponding `snapshot/` directory. Lean versions and dependencies vary by project. The original notes, citations and verification records retain their original scope and dates.
