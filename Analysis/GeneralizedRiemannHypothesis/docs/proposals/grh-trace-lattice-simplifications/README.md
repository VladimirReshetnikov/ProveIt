# A Euclidean lattice proof for the off-diagonal theta estimate

Open **report.pdf** for the two mathematical proposals, their proofs, and the points at which the Lean formalization could use them. The main result is the trace-lattice proof of the Siegel witness and the stronger complementary-rank estimate. The second result calculates the compact unitary Haar mass in its Cayley chart. The application is the repository's Dirichlet GRH development.

## Contents

| Location | Contents |
| --- | --- |
| report.tex | Master TeX source |
| lattices.tex, lattice-port.tex | Trace covolumes, complementary sections, successive minima, packing, tuple multiplicity, and integration with the proposed finite-index count |
| cayley.tex | Compact Haar normalization, elementary recurrence, and implementation boundary |
| record.tex | Source and proposal comparisons, verification scope |
| lean/ | Six independent Lean files proving component theorems |
| checks/ | Reproducible source audits and exact arithmetic regression examples |
| audit/ | Executed checks, external caller inventory, proposal census, and Git revisions |

## Rebuilding the PDF

With a standard TeX Live installation including Latin Modern, run twice from this directory.

    pdflatex -interaction=nonstopmode -halt-on-error report.tex
    pdflatex -interaction=nonstopmode -halt-on-error report.tex

## Checking the mathematics and source anchors

The two example scripts use Python 3 and SymPy.

    python3 checks/check_trace_lattices.py
    python3 checks/check_cayley.py

Set the following paths for the source checks. Use a checkout with the pinned Lean sources, and a Git object database containing the four revisions in audit/revisions.txt to reproduce the proposal inventory.

    repo=/absolute/path/to/ProveIt
    src="$repo/Analysis/GeneralizedRiemannHypothesis/Lean/grh/src"
    python3 checks/audit_trace_callers.py "$src"
    python3 checks/check_cayley_sources.py "$repo"
    python3 checks/audit_proposals.py "$repo"

Each mathematical Lean component can be checked independently. In an environment with the repository's Lean 4.35.0 and cached Mathlib dependencies, set the absolute path to the unpacked archive and run the following from Analysis/GeneralizedRiemannHypothesis/Lean/grh.

    packet=/absolute/path/to/extracted-archive
    for module in "$packet"/lean/*.lean; do
      lake env lean "$module" || exit 1
    done

The output of the six kernel replays and the printed axioms are in audit/verification.txt. The covolume calibration for adelic lattices, conversion from box injectivity to a lattice-volume inequality, analytic Haar integration, and final Lean applications are supplied as paper arguments and porting directions. Whole-package line savings and compilation timings require an integrated change.

## Reviewing the contribution

Read the first two sections of the PDF for the mathematical results. Section 1.6 gives a first port using the source's existing complementary-discriminant identity, and explains precisely how the strengthened bound enters the already proposed row count. Section 2 gives a one-integral proof from the literature and an elementary evaluation of that integral.
