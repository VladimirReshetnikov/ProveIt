# Fourth addendum to the ProveIt guide to Dirichlet GRH

Open **report.pdf**. Its last section gives insertion points for all 31 guide chapters. The
report covers their combined text with the three published addenda at commit
**1801dbbd85a917c56fc31d484546e773fd6c8866**.

The sections on the rank, period map and auxiliary determinant columns follow the
pinned Lean development. The signed power-window criterion, uniform lattice-frame
construction, shifted Hecke bounds, weighted transfer estimate and ray-class refinement
are deductions in ordinary mathematics. The penultimate section states the assumptions
still needed for the independent zeta construction.

## Build

A standard TeX Live installation with Latin Modern, AMS packages, mathtools,
microtype, geometry, titlesec, fancyhdr, booktabs, longtable, tabularx, enumitem
and hyperref is sufficient. From this directory run

    latexmk -pdf -interaction=nonstopmode -halt-on-error report.tex

Alternatively, run pdflatex on report.tex three times. The report needs no network
access or bibliography generator at build time. All editable text is in report.tex
and sections/. Internal cross-references and the source links are clickable.

## Checks

The examples use the Python standard library. From this directory run

    python3 checks/run_examples.py

The programs exercise a non-perfect integral pairing, the ordinary versus divided
derivative, a rational Hecke matrix, shifted partitions, the primitive Fourier
phase, a nonfree self-dual ideal lattice, least-squares comparison of period rows,
and two tame residue-field cases. The integer and rational checks are exact.
The Gaussian tests use truncated numerical sums. The examples illustrate the
proofs for particular inputs.

To verify the source inventory against a ProveIt checkout at the stated revision run

    python3 checks/verify_sources.py /path/to/ProveIt/Analysis/GeneralizedRiemannHypothesis --git /path/to/ProveIt

The first path must contain the indicated revision's working files. The optional
--git argument additionally compares the complete path inventory with Git objects
at the pinned revision. The manifest uses grh/ for Lean/grh/ and guide/ for
docs/guide/. It records ordinary Git blob object names, including the blob header
in the hash, for the full two subtrees. The baseline checks use programs supplied in the
pinned guide. checks/baseline-checks.txt records their output. The cited Lean source
locations were checked at the level of bytes and declaration positions. A full
elaboration and kernel replay of this ProveIt edition was outside this audit.

## Files

- report.pdf and report.tex — the typeset report and its master source
- sections/ — the editable mathematical sections in reading order as specified in report.tex
- checks/source-blobs.tsv and checks/verify_sources.py — source identity and reference checks
- checks/*_checks.py and checks/run_examples.py — examples and their runner
- checks/*results.txt, checks/*verification.txt and checks/baseline-checks.txt — recorded outcomes
- SHA256SUMS — digests of all other files in this archive

The proof and exposition are attributed on the title page. The guide, corrected
addenda, formal sources and original verification record are linked throughout the PDF.
