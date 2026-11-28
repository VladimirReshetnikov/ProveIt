ELIMINATING THE QUOTIENT LATTICE IN THE LINK DISCRIMINANT ARGUMENT
================================================================
Research proposal for the submitted ProveIt RH / Dirichlet-GRH development.
Source pin: 82d756a44de7a44a0a1a14ce974856bad9a1a835
Prepared: 28 November 2026

START HERE
  report.pdf           Complete mathematical report and implementation plan.
  report.tex           Self-contained LaTeX source for that report.
  lean/PORTING_SPEC.txt Detailed source adapter and retained-dependency audit.

REPRODUCIBLE EVIDENCE
  checks/check_stabilized_jacobi.py
      Exact integer, Gaussian-integer and modular regression checks;
      lattice-index checks, worked example and negative controls.
  checks/checks.json    Recorded successful result, using SymPy 1.14.0.
  checks/check_sources.py
      Checks source hashes, declaration anchors and line accounting.
  checks/source_checks.json
      Recorded successful source check at the pinned commit.
  evidence/source_manifest.json
      Source-file hashes, immutable links, declaration locations and census.
  evidence/proposal_prose_manifest.json
      The 56 principal current proposal prose files inspected for duplication.
  evidence/proposal_audit.txt
      Current and recorded historical mechanisms treated as prior proposals.
  MANIFEST.sha256       Checksums of the deliverable files.

REBUILD
  With a standard TeX Live installation (pdfLaTeX, AMS packages, geometry,
  hyperref, booktabs, tabularx, longtable, fancyhdr, microtype, enumitem,
  Latin Modern):

    latexmk -pdf -interaction=nonstopmode -halt-on-error report.tex

  No bibliography download or external image is required. Two or three
  pdfLaTeX runs can be used instead of latexmk.

CHECK THE MATHEMATICS EXAMPLES
  Python 3 and SymPy are required. The recorded run used SymPy 1.14.0.

    python3 checks/check_stabilized_jacobi.py

CHECK THE SOURCE SNAPSHOT
  Obtain ProveIt at the exact pin, including the Lean/grh and docs trees:

    git clone --filter=blob:none --sparse https://github.com/VladimirReshetnikov/ProveIt.git
    git -C ProveIt sparse-checkout set Analysis/GeneralizedRiemannHypothesis/Lean/grh Analysis/GeneralizedRiemannHypothesis/docs
    git -C ProveIt checkout --detach 82d756a44de7a44a0a1a14ce974856bad9a1a835
    python3 checks/check_sources.py /absolute/path/to/ProveIt

STATUS AND SCOPE
  This package contains a proved mathematical replacement, a source-grounded
  porting specification, and exact finite regression checks. It does not
  contain an implemented Lean patch or a new full build/kernel replay of
  the submitted RH/GRH proof. No Lean source reduction has been measured.

  The final statements inspected concern RH and GRH for Dirichlet
  L-functions. The proposed change preserves the exact three-index link
  discriminant inequality and its constants. It is a local simplification:
  565 physical source lines are affected, with a conditional implementation
  estimate of approximately 100-200 net lines saved. The architectural
  gain is removal of IsQuotientBasis and its coordinate-transport layer.

  Novelty is assessed relative to the inspected proposal corpus, including
  historical mechanisms recorded there. No literature-priority claim is
  made for integral splitting or the underlying determinant identity.

ATTRIBUTION
  The source development credits Levent Alpoge with Claude. The ProveIt
  guide and proposal collection are maintained in Vladimir Reshetnikov's
  repository. The report gives immutable source links. No upstream source
  tree is redistributed in this package; evidence files contain hashes,
  paths, declaration names and original analysis of the supplied material.
