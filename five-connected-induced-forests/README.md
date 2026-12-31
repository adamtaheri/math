# A 5-connected planar counterexample to the Albertson–Berman conjecture

**Adam Taheri** · [ORCID 0009-0004-2039-7655](https://orcid.org/0009-0004-2039-7655)

The graph has 267 vertices, 795 edges and 530 triangular faces. It remains connected after deletion of any set of at most four vertices. Its largest induced forest has 133 vertices, so twice its order is 266, strictly less than 267. This answers [Problem 5.2, page 9, of Cames van Batenburg, Goedgebeur and Jooken](https://arxiv.org/pdf/2608.23260v1#page=9).

[Read the preprint](preprint.pdf)

The proof in Sections 1–5 of the [preprint source](source/preprint.tex) is self-contained. Section 6 describes the numbering and the separate finite certificates.

## Inspect the graph

- [G267.edges](verification/G267.edges) lists each undirected edge once in increasing endpoint order. Vertex labels run from 0 to 266.
- [G267.g6](verification/G267.g6) encodes the same labeled graph in graph6.
- [forest133.json](verification/forest133.json) lists the exact vertices used in Section 4. The induced subgraph has 130 edges in three trees of orders 22, 22 and 89.

Run the following from the extracted directory on Linux. The first command checks the package against its file manifest. The second command verifies the exact witness using Python with assertions enabled.

```sh
sha256sum -c SHA256SUMS
(cd verification && python3 -B witness.py)
```

Expected final line

```text
Uniform 133-forest verified. Six induced paths and four edges to pole 0.
```

## Rebuild the paper

Use pdfLaTeX with the standard LaTeX packages listed in [preprint.tex](source/preprint.tex), including the Palatino, Helvetica and Courier font packages. The included vector figures suffice. The following commands were tested with TeX Live 2025.

```sh
mkdir -p build
(
  set -e
  cd source
  pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -output-directory=../build preprint.tex
  pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -output-directory=../build preprint.tex
)
```

The output is `build/preprint.pdf`, seven A4 pages. To edit the drawings, see [figures.py](source/figures.py). Running `(cd source && python3 -B figures.py)` replaces the three figure PDFs. The drawing script was tested with ReportLab 4.4.9 and the Debian DejaVu fonts in `/usr/share/fonts/truetype/dejavu`. It is optional.

## Replay the finite checks

Use a POSIX shell, Python 3.12 with its standard library, GNU C++ with C++17 support and Lean 4.24.0 with its bundled standard library. The tested versions were Python 3.12.14, g++ 14.2.0 and the x86-64 Linux release of Lean 4.24.0. Each check can run on its own. The C++ driver also uses Python for the sphere check. Leave Python assertions enabled. Use a writable temporary directory that permits execution of compiled binaries.

```sh
(
  set -eu
  mkdir -p build
  sh verification/python.sh > build/python.txt
  diff -u verification/expected-python.txt build/python.txt
  sh verification/replay.sh > build/cpp.txt
  diff -u verification/expected-cpp.txt build/cpp.txt
  sh verification/lean.sh > build/lean.txt
  diff -u verification/expected-lean.txt build/lean.txt
)
```

Set `CXX` or `LEAN` to the corresponding executable path if necessary. On the tested toolchain all three comparisons give empty diffs. A different platform can change the Lean version line. The drivers compile into temporary directories, then remove their own temporary files.

### What to check

| Check | Result |
| --- | --- |
| Triangular rotation system | 267 vertices, 795 edges, 530 faces, Euler characteristic 2 |
| Connected after deleting 0, 1, 2, 3 or 4 vertices | 1, 267, 35,511, 3,136,805 and 207,029,130 sets respectively |
| Disk H | 3,648 forests of order 11 and none of order 12 |
| Two optimal disks with both terminals selected | 12,172 forest extensions, all joining the terminals |
| Upper bound with 0, 1, 2 or 3 selected poles | 132, 133, 133, 132 |

**Construction and lower bound.** `construct.py` reconstructs the strips, fans, pentagon fillings and edge set. `witness.py` checks the exact induced edge set for the uniform construction in the paper. Other programs can use different attaining sets. In particular the C++ and Lean witnesses agree with each other and differ from the paper's set.

**Upper bound.** `upper267.cpp` works directly from the edge list. It compares all six copies, tests every 12-set and 11-set in the disk by union–find, and tests all 13,307,904 ordered pairs of maximum disk forests for each terminal state. The four state counts appear in the order neither, x alone, y alone, both. If both poles of a pair are selected, two full connectors would give internally disjoint paths joining them and hence a cycle. Different pairs use disjoint sets of private vertices. This gives the four bounds in the table. Extra edges cannot destroy a cycle. The program checks its attaining set against the entire graph.

The Python checks use different methods. `details.py` groups disk forests by the partition of their selected boundary vertices into components and checks how these components join. `bound.py` branches on explicit cycles in the disk and an auxiliary graph, and `local.py` checks the local restrictions and their placement in the graph. The local label 22 in the latter script denotes an auxiliary vertex.

**Embedding and connectivity.** `sphere267.py` checks the triangular embedding and graph6 encoding. `cuts267.cpp` runs depth-first search on each residual graph after zero to three deletions and uses articulation tests for every possible fourth deletion in increasing order. `independent.py` checks integer coordinates, paths and a forest using the graph data. `geometry.py` and `local.py` also check data in the Lean sources.

### Scope of the Lean proofs

The script builds 22 modules from source with `--trust=0`. The theorem [Cert.answer](verification/Answer.lean) uses the literal edge list in [Edges.lean](verification/Edges.lean). It proves the graph is simple, that every deletion of at most four vertices leaves surviving vertices connected by walks, that every set of at least 134 vertices contains a cycle and that some set of 133 vertices contains none. It includes both a triangular rotation system and an integer drawing certificate. Lean reports exactly `propext`, `Classical.choice` and `Quot.sound` as dependencies of `Cert.answer`.

[Straight.lean](verification/Straight.lean) treats rational segment membership with integer weights and proves strict separation inequalities. [Incident.lean](verification/Incident.lean) separately proves the separating-line statement for two edges sharing an endpoint. The passage to real segments uses linearity as explained in Section 6. Alternatively, the triangular rotation system gives one cyclic link per vertex and two oppositely oriented sides per edge. Gluing the triangles yields a connected closed orientable surface of Euler characteristic two, hence a sphere by the classification of surfaces. These geometric and topological implications are written arguments. The Lean statements do not formalize that classification, the paper's proof as written, or the decoding of external files. The Python checks compare the external encodings with the literal edges.

## Contributions

Adam Taheri directed and coordinated the research. AI agents using OpenAI Codex discovered the construction, developed the proof, wrote the programs and Lean proofs, performed computational and independent checks, and drafted the paper and documentation.
