# A second mathematical addendum to the ProveIt guide to Dirichlet GRH

Open **report.pdf** for the complete report. Its contents, section references and source references are clickable. **report.tex** and the **sections/** directory contain the complete editable source. The appendix maps each of the guide’s 31 chapters to the relevant correction, proof, or dependency check.

The baseline is the [guide at f210fad3ba](https://github.com/VladimirReshetnikov/ProveIt/tree/f210fad3baa046a83a7e0590ac5afe2c6a57bb8f/Analysis/GeneralizedRiemannHypothesis/docs/guide), together with [the first addendum at the same revision](https://github.com/VladimirReshetnikov/ProveIt/tree/f210fad3baa046a83a7e0590ac5afe2c6a57bb8f/Analysis/GeneralizedRiemannHypothesis/docs/guide/addendum).

## Reading the report

| Mathematical question | Sections |
| --- | --- |
| Which theorem is exported and which argument uses it? | 1 |
| What colength does the gluing prime cost, and why does the discarded projector remove little Poincaré mass? | 2–3 |
| Which frame, scalar, and two test forms carry the lower jet bound to the determinant? | 4 |
| How are twists chosen, and what justifies the sign of the ordinary prime discrepancy? | 5–6 |
| Which prime-selection theorems apply at the two J scales, and how can a marked self-dual object supply a coefficient lattice of positive index? | 7 |
| What is the common J16 correction, including the complex-conjugation case? | 8 |
| How can the restricted index, finite denominators, and projection defect be measured? | 9–10 |
| How much filtered transfer is necessary, and how many candidate words are available? | 11 |
| Which simultaneous existence and uniform estimate are still required to obtain the independent zeta proof? | 12 |

The report gives proofs for the replacement passages. Its J-family matrix results have explicit hypotheses. An estimate on actual theta kernels in those equations is a further mathematical assertion. The source audit did not include a fresh Lean compilation.

## Build the PDF

With a standard TeX Live installation, run this in the directory containing this README.

    latexmk -pdf -interaction=nonstopmode -halt-on-error report.tex

The source uses pdfLaTeX, Latin Modern, AMS math/symbols/theorems, mathtools, geometry, xcolor, booktabs, longtable, tabularx, enumitem, microtype, titlesec, fancyhdr, xurl and hyperref. No bibliography processor, shell escape, or external figure files are needed.

## Repeat the checks

From this directory, run the four finite-example scripts with Python 3.9 or later. They use the standard library.

    python3 checks/check_arithmetic.py
    python3 checks/theta_checks.py
    python3 checks/filtered_columns.py
    python3 checks/local_corrections.py

The exact arithmetic checks include orbit linear programs, restricted Hecke indices, generator counts over a ramified DVR, and rational projections. Other examples test conductor and marking counts, frame and character identities, greedy filtered-column selection, and imprimitive character sums. Their outputs are in **checks/results.txt**. **checks/upstream-verification.txt** records the published check commands and their outputs.

**sources.tsv** lists the immutable GitHub file targets cited as hyperlinks in the report, their lines where specified, the first and subsequent report pages on which the link appears, and the Git blob identifiers. It also lists all 22 files of the supplied addendum. The Thorner–Zaman paper is linked by DOI in §7. To compare the inventory to the three source repositories, ensure that their pinned Git objects are available, then run

    python3 checks/verify_sources.py /path/to/ProveIt /path/to/riemann-hypothesis /path/to/RH-Alpoge-Reconstruction

The first argument is VladimirReshetnikov/ProveIt, the second leanprover-community/riemann-hypothesis, and the third jimjamzola/RH-Alpoge-Reconstruction. These repositories need not be checked out at the same date. The script reads exact revisions. Source-alignment and finite-example checks have distinct purposes. The latter provide small instances on which one can test the mathematics without any checkout.

**SHA256SUMS** covers all other files in the archive. To verify them where GNU coreutils is available, run

    sha256sum -c SHA256SUMS
