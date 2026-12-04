# Catenable Sequences in ProveIt — Comparative Technical Review

**Start with `review.pdf`.** Its editable source is `review.tex`, with chapters under `sections/` and bibliography in `references.bib`.

This review covers all fourteen packages in `VladimirReshetnikov/ProveIt/docs/design/catenable-sequences`, pinned to commit **00c5480c999bbb5b70268c22fdb9b98164a0710a** (4 December 2026, 17:07:52 UTC). It compares the contracts, mechanisms, algebraic assumptions, persistence and amortization arguments, implementation behavior, and appropriate workloads. It includes new source-level cost probes as well as rerun supplied correctness checks.

## Main findings

There is no universal winner. FrameDeque, CascadeSeq, GaugeChain, Prism, ResidualRope, SeamDeque, and the Saturation Cost Tree have persuasive *scoped* mechanisms, with materially different interfaces and fixed-parameter assumptions. APFT is a useful general-purpose synthesis, with cold-read allocation and deferred-evaluation qualifications. The spine/fusion family contains useful structural ideas, but its proposed frontier is not established by the supplied code. DirectSparseDeque's constant-query mechanism is credible for a compatible stable layout; its general resizing argument is insufficient. CDFR has a useful fingerprint core but needs probability, power-cache, traversal, and split-analysis corrections.

All selected supplied Python correctness invocations passed. This does not establish asymptotic cost, formal verification, or a head-to-head performance ranking. The report explicitly distinguishes observed implementation discrepancies, mathematical deductions, supported constructions, and unresolved proof obligations.

Representative reproduced findings:

- APFT cold reads after concatenation allocate tree nodes; a default-limit Python recursion failure occurs after 512 two-element concatenations followed by `get(1)`.
- AFSD materializes all old elements when an affine whole action is followed by an endpoint push.
- LLFD's tested split reconstruction has quadratic-height node-unpack counts.
- DSD can rebuild a linear number of element summaries during split/range operations.
- CDFR grows dense power tables linearly on self-concatenation and traverses a growing taller tree during a fixed-prefix LCP/diff comparison.

## Package contents

| Path | Contents |
| --- | --- |
| `review.pdf`, `review.tex`, `sections/`, `references.bib` | Complete review and editable LaTeX build inputs |
| `comparison.csv`, `comparison.json` | Fourteen-design contract and qualification matrix |
| `evidence.csv` | 34 classified findings with pinned source paths, line locators, and reproduction artifacts |
| `source_manifest.json`, `source_manifest.csv` | Git blob identifiers, SHA-256 values, sizes, and pinned URLs |
| `sources/` | All 183 reviewed text artifacts, byte-verified against Git blobs |
| `analysis/tests/` | This review's raw supplied-suite logs and JSON receipts |
| `analysis/audit_code/` | Three review-specific instrumentation scripts |
| `analysis/structural_audit_results.json`, `analysis/algebra_tests.json`, `analysis/environment.json` | Counters, run registry, and execution environment |
| `audit_counts.csv`, `figures/audit_counts.pdf`, `figures/audit_counts.png` | Measured series and plotted audit results |
| `reproduce_checks.py`, `make_audit_figure.py`, `build_review.py` | Reproduction and build entry points |
| `pdf_validation.json`, `build_transcript.txt` | Final document checks and build output |
| `UPSTREAM_LICENSE.txt` | Repository-root MIT No Attribution license, fetched at the pinned commit |
| `SHA256SUMS` | SHA-256 checksums for delivered package files |

The source snapshot includes documentation, TeX, code, tests, and original recorded results. The original packages' 39 binary PDF/PNG files are cataloged in the JSON manifest but are not duplicated. Some original manuscripts therefore refer to original figures absent from this snapshot. **All inputs needed to rebuild this review are included.** Upstream result files in `sources/` are distinct from this review's rerun evidence in `analysis/`.

## Reproduce the review

Run commands from this extracted directory with Python 3.12 or later:

```sh
python3 reproduce_checks.py --verify-sources
python3 reproduce_checks.py --audits
python3 reproduce_checks.py --supplied
```

The checks use Python's standard library. `--audits` runs the three review probes. `--supplied` invokes the 20 selected supplied correctness commands; this can take several minutes. The wrapper copies sources into a temporary directory before execution, preserving upstream files and the saved original review evidence. Fresh logs and receipts go to `rerun_results/`. The APFT recursion failure is caught and recorded as an expected finding; it is not treated as a successful query. Exact timing and a runtime's recursion threshold can vary.

To regenerate the figure, install Matplotlib in your Python environment and run:

```sh
python3 make_audit_figure.py
```

To rebuild the report, use a conventional TeX Live installation with pdfLaTeX and BibTeX, or Tectonic:

```sh
python3 build_review.py
```

The script uses a working pdfLaTeX installation when available, running BibTeX and the necessary additional passes; otherwise it uses Tectonic, which resolves bibliography and reruns automatically. You can choose explicitly with `--engine pdflatex` or `--engine tectonic`. Tectonic may obtain its standard TeX resources on the first build; use `--cached` to require local resources. Required packages are declared in `review.tex`: geometry, fontenc/lmodern, microtype, AMS packages, mathtools, booktabs, longtable, tabularx, array, pdflscape, graphicx, xcolor, enumitem, fancyhdr, listings, float, needspace, TikZ, xurl, and hyperref. The included audit figure means Matplotlib is not required merely to rebuild the PDF.

## Evidence limits and source integrity

The review used Python 3.12.16. Rust and Haskell ports were inspected but not executed because Cargo, GHC, and runghc were unavailable. It did not rerun all upstream timing benchmarks or figure-generation scripts. GaugeChain's optional moment-extension suite was inspected but not rerun. A finite test suite is not a proof of a universal theorem or a complexity bound. The report compares exact contracts and structural costs rather than presenting incomparable wall-clock timings as a ranking.

All 183 text files match their original Git blob hashes. Retrieval initially introduced an extra final newline in some working copies; that newline was removed only where doing so exactly restored the recorded Git blob. Earlier raw test-copy certificates may include the formatting-only retrieval newline in a source hash. `source_manifest.json` is the authority for the delivered upstream bytes, and the reproduction wrapper uses that verified snapshot.

The source papers' strong titles and claims are recorded as claims, not silently endorsed. External primary references are supplied for the relevant established baselines; this is not an exhaustive novelty or priority search. Repository manuscripts are attributed to the repository rather than assigning inferred human authorship.
