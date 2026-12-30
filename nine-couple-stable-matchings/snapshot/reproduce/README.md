# The maximum number of stable matchings for nine couples

**[Adam Taheri](https://orcid.org/0009-0004-2039-7655) · Computational supplement · 30 December 2026**

Please cite Adam Taheri (2026), *The maximum number of stable matchings for nine couples*, Zenodo, [10.5281/zenodo.25774326](https://doi.org/10.5281/zenodo.25774326). See [CITATION.cff](CITATION.cff).

The original programs and Lean proofs use the MIT License. The paper, documentation and data use CC BY 4.0. See the [license scopes](LICENSE.md) and [Tohid Atashbar’s attribution](THIRD_PARTY.md) for the underlying profile.

For complete strict preferences, the maximum is 420. Tohid Atashbar supplied the attaining example. The upper bound follows from the mathematical reduction in the paper and an exhaustive computation. Lean 4 checks parts of that argument. The full upper bound still depends on the numerical computations. AI systems were used under the author's direction for the proof, computations, verification and writing.

This directory is self-contained apart from the stated tools. No service, account, network access, precompiled binary or separate certificate download is required. Start in the directory containing this README and run.sh. Keep a pristine copy and work in a disposable extraction.

## Quick checks

Use Linux x86-64, GNU coreutils and Bash, and Python 3.12 with standard library and assertions enabled. The reference C++ environment was GCC 14.2, libstdc++, OpenMP, BMI2, Zstandard CLI and development library 1.5.7. For the proofs use Lean 4.33.1 with Std and leanc on PATH. There is no Mathlib dependency. See [the toolchain pin](M9-complete/lean/lean-toolchain). Read the scripts before execution. Keep C++ assertions enabled. Use the pinned versions for exact hashes, identifiers, serialized data and log comparisons.

    sha256sum --quiet -c SHA256SUMS
    bash run.sh records
    bash run.sh lean
    bash run.sh example

* **records** needs only the shell tools and Python. It recounts the stable matchings by both orientations of the assignment and checks all saved worker ledgers, progress counters, summary multisets, initial upper bounds and controls. [verify-table.py](verify-table.py) also reconstructs the table in Section 10 of the paper. The logged comparisons are evidence about the saved runs. This mode does not execute the full searches.
* **lean** recompiles the 17 primary proof modules and the auxiliary proofs. It checks the proof transcripts and runs the compiled allocation test for 66,833 operators. It also checks the cost-62 example over 24 supplied arcs using kernel reduction. See [the formalization guide](CHECKS.md).
* **example** builds the numerical graph from source and computes its gains. It regenerates the cost-62 tape, compares the exported rows with the Lean literals, and independently inspects that tape. Expect one job, four visits, three nonempty frontiers and no successful terminal. The graph takes the bulk of the time even for this small example. Allow several minutes and at least 4 GiB free disk. This mode uses the C++ environment and Python.

## Full calculation

Start with a fresh copy for the full run. On the reference machine the CPU quota was four cores and RAM was 16 GiB. Allow at least 12 GiB free disk for the full build and temporary data. Run stages serially. The command below also performs the proof checks.

    WORKERS=4 bash run.sh full

This command stops at the first failed assertion, file comparison or process. Success ends with the line “PASS full”. It invokes the following stages from the root in order. Individual commands may also be run for diagnosis.

    bash M9-complete/verify.sh all
    bash independent/replay.sh all
    bash formal/verify.sh regenerate
    GRAPH="$PWD/M9-complete/build" bash kernel2/verify.sh all

1. [Primary computation](M9-complete/verify.sh). The order-seven subcalculation, five-label tests, graph, gain table, port checks, positive controls and complete negative search are rebuilt. Every fresh ledger is sorted by job number and compared with its reference file. [Order seven](M9-complete/proof/Order7.md) details the smaller input. The forward graph has 87,455 vertices and 58,694,139 arcs.
2. [Second traversal](independent/replay.sh). A separate implementation of the projection and routing uses the common graph and first cut. It checks the arithmetic inequalities, the exact cuts and all exceptional jobs. Agreement is evidence against implementation errors. It cannot rule out an omission common to both traversals.
3. [Certificate regeneration](formal/verify.sh). The C++ emitter rebuilds every branching record. The script checks the [ten file hashes](formal/raw.sha256), reconstructs the Lean split declarations, checks shapes with a compiled Lean program, then inspects every branch and rejection using C++ and compares the resulting job records. These files are generated in formal/forest. There is no need to distribute a second copy of them.
4. [Local kernel example](kernel2/verify.sh). This validates the semantic checker over explicit data for cost 62, including the version without prefix symmetry. It also compares the native export with the literals.

The full runs are substantial. At cost 72 alone the recorded CPU times were approximately 2,319 seconds for the primary traversal, 2,332 for the second, 2,069 for the emitter and 2,401 for the inspector. These are processor times for individual stages. Smaller costs, graph production and audits add further time. Binary formats and some ordering conventions depend on the reference environment. A mismatch must be investigated before treating a replay as successful.

## Checkpoints and interpretation

| Quantity | Expected value |
|---|---:|
| Stable matchings in Atashbar's instance | 420 |
| Distinct stable pairs there | 76 |
| Assignments tested in each recount | 362,880 bijections |
| Complete seven-couple candidates tested at 86 | 20,845,132 |
| Seven-couple routings at 86 | 0 |
| Negative jobs per traversal at 421 | 388,423 |
| Visits per traversal | 1,449,047,724 |
| Empty routing sets at visits | 1,044,379,029 |
| Successful terminals at 421 | 0 |
| Cost-67 control at 420 with prefix symmetry | 2 paths |
| Same control without prefix symmetry | 224 paths |

The primary and secondary executables emit one row per job. Columns record the job index, implementation-specific state, initial score, visits, nonempty visits, primary edge-test counter (reserved zero in the second run), terminal successes and best terminal score. Within a traversal, contiguous indices and exact totals are required. Across traversals [comparison.py](independent/comparison.py) compares the multiset of columns 3, 4, 5, 7 and 8 at each cost. Equal summaries can repeat. The ledger does not encode gate words. Coverage depends on the proof of the generator and the regenerated branch and routing checks.

The [example and attribution](THIRD_PARTY.md), [proof map](CHECKS.md), [arithmetic audit](independent/results/transfer.log), [job comparison](formal/logs/comparison.log) and [source manifest](SHA256SUMS) are included. Build products stay under the component directories. Use a clean extraction to rule out reuse of existing cache files.
