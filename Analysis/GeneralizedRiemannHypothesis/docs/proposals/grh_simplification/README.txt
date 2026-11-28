DIRECT NEIGHBOUR LATTICES AND TORUS FOURIER RECONSTRUCTION
Review of the supplied ProveIt RH / Dirichlet-GRH development
28 November 2026

START HERE
  grh_simplification.pdf       Complete mathematical report.
  grh_simplification.tex       Editable LaTeX source; no external assets needed.

MAIN RECOMMENDATION
Define the finite neighbour lattice by its congruences and use an integral
isometric section C = i + k c to evaluate the zero term. The section's adjoint
does the work currently done by a chosen neighbour unitary and its lifted
columns. A compact-average argument identifies the vacuum line for a self-dual
lattice without choosing a unitary generator of that lattice.

The already proposed finite Weil-column, Galois-transport and supplied-neighbour-
unitary shortcuts are explicitly excluded from the novelty and deletion budget.

INDEPENDENT SECOND RECOMMENDATION
Replace the custom compact-character reconstruction layer by ordinary torus
Fourier reconstruction after multiplication by the compact Weyl denominator.
Keep the open-orbit calculation and exact formal-degree normalization.

STATUS
These are mathematical simplification proposals, with complete arguments under
named existing source inputs and detailed migration boundaries. No replacement
Lean module has been compiled. No full build or independent kernel replay of
the upstream RH/GRH development was performed. Exact finite computations check
phases, support and residue conventions; they are not proofs of adelic or GRH
theorems. Source ranges are gross affected regions, not measured net deletions.

SOURCE SNAPSHOTS
Initial analysis: 065d677592940df3a48762d427d3efa6bd3acdef
Final source/proposal audit: 5719b1e3620ac993a600a9fcd8ae28e6e6ace986
The principal target source files are identical at these two commits.
The exclusion inventory includes 56 named current/historical packages, with
read depth and provenance recorded in audit/novelty_summary.json and .tsv.

REPRODUCE
From this directory, with Python 3:
  python3 checks/verify_heisenberg.py --out checks/heisenberg_results.json
  python3 checks/verify_neighbour.py --out checks/neighbour_results.json
With a git checkout containing the recorded revisions:
  python3 audit/audit_sources.py /path/to/ProveIt --out audit/source_manifest.json
With a standard TeX Live installation:
  latexmk -pdf -interaction=nonstopmode -halt-on-error grh_simplification.tex

CONTENTS
  formalization/porting_plan.md       Proposed lemmas and exact retained contracts.
  audit/source_manifest.json          Immutable source links, blobs, counts, uses.
  audit/replacement_regions.csv       Disjoint main and secondary source ranges.
  audit/novelty_summary.*             Conservative proposal exclusion inventory.
  audit/proposal_audit.md             Review depths and near-neighbour comparisons.
  checks/verify_heisenberg.py         Exact cyclotomic finite operator checks.
  checks/verify_neighbour.py          Exact hyperplane/dual-line/section checks.
  checks/*_results.json              Outputs from the included checkers.
  review/mathematical_review.md       Independent critical review of the main route.
  review/rejected_radial_route.md     Why a more aggressive Casimir shortcut fails
                                    to provide the required normalization.
  BUILD_STATUS.json                  What was and was not checked.
  MANIFEST.sha256                    Integrity hashes of the deliverables.

ATTRIBUTION
The supplied Lean development attributes the proof to Levent Alpoge, with
Claude. The repository is VladimirReshetnikov/ProveIt. Its README describes the
source as Apache-2.0 and credits Mathlib. This archive distributes a new review,
proofs, audit metadata and independent Python checkers, not a copy of the upstream
Lean proof. The underlying Heisenberg/stabilizer and Weyl integration mathematics
is classical; the proposals concern its application to the inspected source.
