PROVEIT DIRICHLET-GRH SIMPLIFICATION AUDIT
28 November 2026

Source pin:
  VladimirReshetnikov/ProveIt
  f5113b0d7c580651d0850da55758e235e3ab696b
  https://github.com/VladimirReshetnikov/ProveIt/tree/f5113b0d7c580651d0850da55758e235e3ab696b/Analysis/GeneralizedRiemannHypothesis

RESULT AND LIMITS
-----------------
The report proves an elementary rational projector theorem for the common
kernel of determinant-power hyperplane-subgroup averages. Its safe connection
to the current source is the hybrid identity

  p_allow = p_reg * e_M.

The existing squarefree label projector p_reg and primitive witness conditions
remain necessary in this proposal. Suitable twisted Steinberg types survive
e_M alone and have nonzero local monodromy. Thus dropping p_reg does not supply
the source's finite-type / potential-crystallinity hypotheses.

The proposal is new relative to the reviewed proposal corpus. No claim of a
new general mathematical theorem in the literature is made. This audit has
not established a significant net shortening of the complete GRH proof.
The source spans measured here are gross partial-rewrite targets, not a net
deletion budget. The full GRH development was not rebuilt.

START HERE
----------
  report.pdf       Complete report, with proofs and pinned source references.
  report.tex       Editable LaTeX source; bibliography is embedded.
  manifest.json    Source, dependency, verification, and artifact scope.
  CHECKSUMS.sha256 SHA-256 hashes of all other files in the archive.

The remaining files are organized as follows:

  proofs/KernelCodimension.lean
    Three standalone finite-dimensional linear-algebra theorems.
  proofs/KernelCodimensionAxioms.lean
    Prints the three theorems' axiom dependencies.

  checks/verify_core.py
    Compiles the delivered Lean files using an existing built Mathlib checkout;
    verifies the printed axiom lists and uses a temporary object directory.
  checks/check_projector.py
    Exact rational checks of the finite-group projector in eleven small cases.
  checks/source_audit.py
    Read-only source census and Main import closure at the pinned commit.
  checks/kernel_projector_metrics.py
    Read-only measurements of the candidate source regions at that commit.
  requirements.txt
    The Python dependency for the finite-group computations.

  evidence/verification.json
    Successful replay of the delivered Lean certificate, including all three
    axiom lists. Temporary absolute paths record this run, not prerequisites.
  evidence/compilation.json and evidence/axioms.json
    Earlier successful elaboration and axiom-printing records for the same
    certificate (before its archive directory layout and header were finalized).
  evidence/projector_checks.json
    Eleven exact finite-group computations, including two explicit twisted
    Steinberg survival checks. The general-rank proof is in report.tex.
  evidence/source_audit.json
    Source counts, import-closure records, and source-file SHA-256 hashes.
  evidence/kernel_projector_metrics.json
    Exact gross source spans and their source hashes.
  evidence/existing_proposals.txt and evidence/existing_proposals.json
    Current-proposal inventory, mechanisms, primary references, and exclusions.
  evidence/kernel_projector_novelty_certificate.txt
    Detailed comparison with the closest existing and historical proposals.
  evidence/hyperplane_kernel_projector.txt
    Expanded elementary projector proof and source endpoints.
  evidence/hybrid_refactor.txt
    Expanded safe hybrid proof, tensor factorization, retained quantitative
    estimates, and the outstanding Lean adapters.
  evidence/architecture_audit.txt
    Dependency and arithmetic-interface audit.

All evidence prose is plain UTF-8 text; some files use Markdown notation for
readability. The report states the final conclusion if an exploratory note
also discusses an explicitly abandoned enlargement.

REBUILD THE PDF
---------------
Use an ordinary TeX Live / MiKTeX installation with pdfLaTeX, Latin Modern,
AMS packages, mathtools, microtype, geometry, booktabs, tabularx, longtable,
enumitem, xcolor, fancyhdr, listings, hyperref, and xurl.

From this directory:

  latexmk -pdf -interaction=nonstopmode -halt-on-error report.tex

Alternatively, run the following command three times to resolve the contents,
cross-references, and embedded bibliography:

  pdflatex -interaction=nonstopmode -halt-on-error report.tex

The PDF was generated with pdfTeX 1.40.26 and visually checked. A regenerated
PDF can differ byte-for-byte because of timestamps and TeX versions.

RERUN THE EXACT FINITE-GROUP CHECKS
---------------------------------
Requires Python 3.10+ and SymPy; the recorded run used SymPy 1.14.0.
The script enumerates small groups and uses exact rational matrices. It may
take several minutes. It does not require the ProveIt repository.

  python3 -m pip install -r requirements.txt
  python3 checks/check_projector.py --output projector_checks_rerun.json

The eleven cases cover prime q only. The paper theorem covers all finite
fields. Finite examples do not replace the general proof.

REPLAY THE LEAN CERTIFICATE
--------------------------
Prerequisites:
  Lean 4.35.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc;
  Mathlib commit 56a005855ea17e0b0958f73ec801ae140b0a1679,
  with its imported modules and package dependencies already built.

These match ProveIt's pinned toolchain and lake-manifest.json. Supply absolute
paths to the Lean executable and Mathlib checkout:

  python3 checks/verify_core.py \
    --lean /absolute/path/to/lean \
    --mathlib /absolute/path/to/mathlib4 \
    --output verification_rerun.json

The script does not run Lake, fetch packages, or modify Mathlib. It constructs
LEAN_PATH from the existing build directories, compiles the certificate into
a temporary directory, and checks that each theorem reports exactly:

  [propext, Classical.choice, Quot.sound]

This checks the common-kernel dimension inequality only. It does not formally
check the group-algebra construction, subgroup indices, hybrid equality,
Galois obstruction, product projector, or any modified GRH proof.

REPRODUCE SOURCE MEASUREMENTS
----------------------------
Use a ProveIt checkout at the source pin listed above, containing at least
Analysis/GeneralizedRiemannHypothesis/Lean and docs/proposals. Both measurement
scripts reject a different HEAD commit. They read the working-tree content;
use an unmodified checkout to reproduce the recorded hashes.

  python3 checks/source_audit.py /absolute/path/to/ProveIt \
    --output source_audit_rerun.json

  python3 checks/kernel_projector_metrics.py /absolute/path/to/ProveIt \
    --output kernel_projector_metrics_rerun.json

The lexical token scan blanks nested comments and strings. Its negative
result is not a Lean kernel certificate. The import graph is a module graph,
not a theorem-level dependency-minimal proof extraction.

CHECK THE ARCHIVE CONTENTS
-------------------------
Before rebuilding files, run this from the extracted archive directory:

  sha256sum -c CHECKSUMS.sha256

The checksum list does not hash itself. No .olean files, external repositories,
downloaded research papers, or TeX auxiliary files are included.

SOURCE ATTRIBUTION
------------------
The analyzed development and existing proposals are by their respective
authors in Vladimir Reshetnikov's ProveIt repository. This archive contains
new analysis, a small new certificate, and reproduction utilities; it does
not relicense or redistribute the full repository or its dependencies.
External mathematical references are listed in report.tex and report.pdf.
