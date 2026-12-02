# Three conditional advances in asymptotic complexity

Prepared for Vladimir Reshetnikov — December 2, 2026.

This archive contains three complete research manuscripts derived from the
stipulated results in the ProveIt theorem collection, including its web
subdirectory. All claimed source results are accepted as requested. The new
arguments are proved separately and their exact dependencies are recorded.

## Start here

Read [research_overview.pdf](papers/research_overview.pdf) for the results,
proof architecture, interpretation and scope.

| Manuscript | Main conclusion |
|---|---|
| [quantum_degree_removal.pdf](papers/quantum_degree_removal.pdf) | Removes the maximum-degree restriction for subexponential approximation of sparse two-local quantum ground energies. For fixed C and epsilon, the deterministic bit time is polynomial in the input length times exp(O(n log log log n / log log n)). Includes a weighted dense corollary. |
| [scalar_coefficients.pdf](papers/scalar_coefficients.pdf) | One cubic coefficient has optimal logarithmic exponent 1/2 outside characteristics 2 and 3, linear complexity in characteristic 2, and constant complexity in characteristic 3. Establishes a broader quadratic threshold, including regular implicit computation. |
| [local_algebras.pdf](papers/local_algebras.pdf) | Explicit commutative local algebras have multiplication exponent 9/8 in their dimension. In characteristic 2, an easy and a hard algebra on the same coordinate space have identical one-element functional calculus. |

Every PDF has a complete matching LaTeX source in the same directory.
The overview is a guide; the companion manuscripts contain the full proofs.

## Source snapshot

Repository: https://github.com/VladimirReshetnikov/ProveIt

Commit: e5cf580f3f474a983f3c1122c8a5af9cac276b42

The source ledger in [provenance/source_ledger.json](provenance/source_ledger.json)
contains exact paths, immutable links, Git blob SHA-1 values, SHA-256 values,
and the dependency map. The accepted premises are summarized in
[provenance/accepted_inputs.md](provenance/accepted_inputs.md).
The archive does not bundle or modify the upstream repository.

## Reproduce the finite checks

Use Python 3.10 or later. Install the dependencies in your preferred virtual
environment:

    python -m pip install -r requirements.txt
    python code/verify_all.py

The runner executes all three independent reference programs and writes JSON
reports to verification/. It reports failure if any program fails.
Individual commands, run from the archive root, are:

    python code/verify_quantum_degree_removal.py --output verification/quantum_verification.json
    python code/verify_scalar_series.py --output verification/scalar_verification.json
    python code/local_algebras_reference.py --output verification/local_algebras_verification.json

Recorded results:

| Program | Cases | Nature |
|---|---:|---|
| Quantum | 814 | 752 numerical checks of tomography, information and moment penalties; 62 exact rational/integer checks of error budgets and degree constants |
| Scalar | 257,157 | Exact symbolic and integer identities, including 256,544 chirp exponent identities |
| Algebra | 27,102 | Exact finite-field and rational checks, including 4,096 exhaustive tiny-algebra associativity checks |

These counts describe the checks implemented, not independent proofs of the
theorems. The quantum numerical checks use deterministic random seeds and
floating-point tolerances. The algebra reference implementation deliberately
uses ordinary matrix multiplication. None of the programs implements the
stipulated fast model counter or proves an asymptotic lower bound by experiment.

## Rebuild the PDFs

The sources are standalone LaTeX documents with embedded bibliographies.
Tectonic was used for the delivered PDFs. With Tectonic installed:

    make pdfs

Alternatively, from papers/ run Tectonic on each source:

    tectonic research_overview.tex
    tectonic quantum_degree_removal.tex
    tectonic scalar_coefficients.tex
    tectonic local_algebras.tex

A conventional LaTeX installation can run pdflatex twice on each source.
Standard packages include amsmath, amssymb, amsthm, mathtools, lmodern,
microtype, geometry, hyperref, booktabs, fancyhdr, enumitem, bookmark and xurl.
No shell escape, external image assets or separate bibliography processor is
required. Initial Tectonic compilation may download missing standard packages.

## What the claims mean

- The quantum bound concerns fixed additive energy-density accuracy and
  two-local qubit inputs. Sparse inputs are deterministic; the weighted dense
  extension is randomized. Its error is epsilon times the sum of interaction
  norms. It is not a relative error guarantee for the ground energy.
- A logarithmic exponent of 1/2 means a lower bound N sqrt(log N), with upper
  bounds N(log N)^(1/2+delta) for every fixed positive delta. It does not assert
  the endpoint upper bound N sqrt(log N).
- An exact algebraic exponent of 9/8 is an infimum exponent with arbitrarily
  small positive slack in the upper bound. It does not assert an endpoint
  Theta(D^(9/8)) operation count.
- Finite-field algebraic lower bounds concern formal identities. In particular,
  the formal characteristic-2 unit-inversion map has linear complexity with a
  variable scalar coordinate, whereas inversion on the normalized unit group
  is the identity.
- Novelty is presented relative to the inspected catalog and targeted source
  comparison. Worldwide priority and independent Lean verification are not
  asserted. See review/novelty_and_scope.md.

## Contents

- papers/: four PDFs and their matching TeX sources.
- code/: three reference programs and a common runner.
- verification/: recorded JSON results and a build/review report.
- provenance/: accepted inputs and exact source identifiers.
- review/: mathematical review notes and novelty/scope assessment.
- requirements.txt and Makefile: reproduction instructions in executable form.
- SHA256SUMS: integrity manifest for all other packaged files.

To verify integrity on systems with sha256sum:

    sha256sum -c SHA256SUMS

Regenerating reports or PDFs may change their bytes, so validate the delivered
manifest before rebuilding. PDF metadata and numerical library versions can
affect bit-for-bit reproduction without changing mathematical content.

