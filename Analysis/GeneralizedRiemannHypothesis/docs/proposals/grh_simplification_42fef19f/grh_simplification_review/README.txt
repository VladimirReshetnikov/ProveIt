GRH PROOF SIMPLIFICATION REVIEW
Pinned source: 42fef19fc350f962f2764d4f969997453437fe61

Start with report.pdf. report.tex is the complete, independently compilable
LaTeX source. The main proposal replaces the Rallis neighbour-lattice count
by a two-index sublattice-zeta majorant after explicit auxiliary-rank changes.
A second proposal uses graded Cayley coordinates for the Bessel unipotent
Haar construction; a short block-LDU alternative is included.

STATUS
The mathematical replacement estimates and chart arguments are proved in
the report. Source contracts, actual rank obstructions, revised dimensions,
character/weight identities, and a representative enlarged norm budget were
checked. This archive is a research/refactoring proposal, not a completed
Lean patch, a fresh build of the original repository, or a certification of
its terminal RH/GRH theorems. Net source savings are not measured.

CONTENTS
  report.pdf / report.tex
  port/contracts.txt                 Proposed APIs and integration order
  audit/source_manifest.json          Pinned file hashes and gross line regions
  audit/proposal_exclusions.tsv       Current and historical exclusions
  audit/proposal_prose_manifest.json  Evidence files and review scope
  audit/review_scope.txt              Additionality and source limitations
  audit/rank_inflation_review.txt     Dimension, character and budget audit
  audit/verification.json            Compilation and check status
  checks/check_ranks_and_constants.py Exact rational / symbolic rank checks
  checks/ranks_and_constants_result.json
  checks/cayley_symbolic_check.py     Exact 10- and 14-coordinate chart checks
  checks/cayley_symbolic_result.json
  checks/audit_sources.py             Reproduce source fingerprints
  SHA256SUMS                         Checksums of delivered files

REPRODUCE
  pdflatex -interaction=nonstopmode -halt-on-error report.tex
  pdflatex -interaction=nonstopmode -halt-on-error report.tex
  python checks/check_ranks_and_constants.py
  python checks/cayley_symbolic_check.py
  python checks/audit_sources.py /path/to/ProveIt

The Python checks use SymPy (tested with 1.14.0). LaTeX uses standard
article/amsmath/booktabs/longtable/tabularx/geometry/hyperref packages.
The source-audit script requires the pinned checkout with Lean/grh,
docs/guide, and docs/proposals available. None of the checks runs Lean.

The source and guide remain credited to their original authors as recorded
by the repository. The archive contains an original analysis and evidence
inventory, not a redistribution of the entire original proof.
