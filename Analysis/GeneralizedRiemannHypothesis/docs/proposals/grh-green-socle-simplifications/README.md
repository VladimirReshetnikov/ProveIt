# A shorter finite-field calculation in the theta-lift proof of Dirichlet GRH

Open **report.pdf**. It contains the full mathematical proofs, source references, overlap analysis and integration boundaries. The master TeX source is report.tex. Its chapters are in green, fibres, and cm. The source analysis is pinned to VladimirReshetnikov/ProveIt at f05a07be3bda29ddd100931fdb4bb28aeeaaa52b.

The principal recommendation is to compute the local Green class function from the weighted Möbius polynomial of its primary socle. The first implementation target is the exact character degree by counting flags, which can use the repository's existing scalar evaluation. Two independent chapters treat short ramified forms and an optimal finite test for integral CM sections.

## Reproduce the checks

From the extracted directory, using Python 3.10 or later:

    python3 green/check_green.py
    python3 fibres/check_fibres.py
    python3 cm/check_dyadic.py

For Lean, use the repository's Lean/grh project with its Mathlib dependency at 56a005855ea17e0b0958f73ec801ae140b0a1679 and Lean 4.35.0. With the pinned project dependencies installed and the build cache available, run:

    bash verify_lean.sh /absolute/path/to/ProveIt/Analysis/GeneralizedRiemannHypothesis/Lean/grh

The script compiles the modules to a temporary directory and runs leanchecker on each. The output is in evidence/lean-check.txt. The file evidence/hall-axioms.txt includes separate axiom reports for the Hall support and Gaussian polynomial lemmas. These are independent Lean modules. The full project refactor is a proposal.

The source block and proposal counts can be regenerated from a ProveIt clone containing the pinned commit:

    python3 evidence/audit_sources.py /path/to/ProveIt /path/to/audit-output

Build the report from the root of the extracted directory:

    pdflatex -interaction=nonstopmode -halt-on-error report.tex
    pdflatex -interaction=nonstopmode -halt-on-error report.tex

The underlying theta-lift proof is credited to Levent Alpöge with Claude in the supplied sources. This archive analyzes changes to that proof. It includes original standalone verification files.
