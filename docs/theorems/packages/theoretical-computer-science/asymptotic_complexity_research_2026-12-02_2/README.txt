ASYMPTOTIC COMPLEXITY RESEARCH
Prepared for Vladimir Reshetnikov, 2 December 2026

READ FIRST
  asymptotic_complexity_research.pdf
  This combines a research overview and three complete papers.

PRINCIPAL RESULT
  Assuming the catalogued weighted dependency-path evaluator, a T-step
  logarithmic-word RAM with data-dependent addresses can be simulated in
  O-tilde(T^(2/3)) deterministic ordinary-Turing-machine space.
  The exact RAM model, fixed word semantics, input access, totalization,
  replay construction and polynomial address assumption are in Paper I.

PAPERS
  papers/serial_memory_space.tex and .pdf
    Direct random-access space simulation; multidimensional tapes;
    switching and anisotropic movement; hierarchy consequences.

  papers/tensor_contraction.tex and .pdf
    Sharp maximum-degree parity law for K4-minor-free tensor contraction;
    arbitrary dimensions, uniform maximum-volume bound and scalar workspace.
    The complete proof text is in papers/tensor_core.tex.

  papers/smoothness_separation.tex and .pdf
    Positive-measure smooth-circuit lower bounds; countable/randomized
    execution; continuous representations and derivative growth.

ASSUMPTIONS AND PROOF STATUS
  The requested repository's claimed results are accepted as mathematical
  inputs. Each paper states precisely which input it uses. The new
  deductions have complete written proofs. Their general statements are
  not proved by finite tests, and no new Lean/Rocq formalization is claimed.
  Historical priority beyond the inspected catalog and targeted literature
  checks has not been established. See ASSUMPTIONS_AND_NOVELTY.txt.

SOURCE SNAPSHOTS
  ProveIt:     32c005025df9c00675e0ad566e1e9a67ec246f94
  openai/math: 3344da59991ed94f9ba711217b29c1d760badfa6
  Exact source URLs, roles and available blob hashes appear in sources.json.
  Upstream repositories and manuscript sources are not redistributed here.

REBUILD PDFs
  Install Tectonic, or a complete TeX distribution providing latexmk.
  From this directory run:

    python3 build.py

  This compiles the individual papers first and then the combined PDF.
  The combined LaTeX uses pdfpages to include the separately built papers.
  A TeX engine may fetch packages on its first run. The source files use
  conventional LaTeX packages. The delivered PDFs were compiled with Tectonic.

REPRODUCE FINITE CHECKS
  Python 3.10+ is recommended. Install the dependencies, then run:

    python3 -m pip install -r requirements.txt
    python3 code/run_checks.py

  The runner saves execution logs and JSON results in checks/.
  Individual scripts can also be run directly.

  verify_serial_memory.py uses Python's standard library. It checks raw
  controller replay and unique histories, weighted DAGs, offset averaging,
  integer rounding and movement-profile constructions.

  verify_tensor.py uses NumPy and NetworkX. It implements an exact integer
  contraction scheduler, compares against brute-force contraction, tests
  graph invariants, and maximizes the accepted exponent formula using
  rational arithmetic. Its contraction routine uses ordinary arithmetic;
  it does not implement the imported fast multiplication algorithm.

  verify_smoothness.py uses SymPy. It checks mixed finite differences,
  Taylor composition, permanent translation, and exact operation counts.

  Runtime versions used for the delivered checks are in
  checks/runtime_versions.json. Saved verification reports contain all
  checks' counts and their limits.

SCOPE
  The simulation concerns bounded-word serial memory and can use enormous
  time; it returns an outcome rather than a materialized final memory.
  Tensor results count field operations and distinguish fixed-graph
  exponents from bounds uniform in growing graph size.
  The smooth-circuit approximation result charges an arbitrary unary
  polynomial as one primitive; it is a representation theorem, not a
  polynomial-time finite-bit algorithm. Its derivative-growth constant
  is positive but not explicitly estimated.

FILE INTEGRITY
  SHA256SUMS.txt records the delivered files, excluding that checksum list
  itself. Rebuilding PDFs or rerunning checks may change file hashes.
