# Corrections to the Dirichlet GRH guide

The [22-page audit](report.pdf) gives the new findings and replacement proofs. The [293-page reading edition](reading-edition/riemann.pdf) incorporates them and the earlier corrections into the guide's original chapter order. The source snapshot is [ProveIt commit 1df7b197a34ccc6d42e47bfffd3ddd847afa769f](https://github.com/VladimirReshetnikov/ProveIt/tree/1df7b197a34ccc6d42e47bfffd3ddd847afa769f/Analysis/GeneralizedRiemannHypothesis).

## Where to read

| Question | Audit |
| --- | --- |
| What exactly was false or missing? | Section 1 and its findings table |
| Why does the upper norm estimate have one factorial per row? | Section 2 |
| How is the Bessel period made nonzero, and what does its cutoff do? | Section 3.1–3.3 |
| When can a finite J14 seed be prescribed on a representative? | Section 3.4 |
| Which second moment is actually bounded at the last sieve step? | Section 4.1, including a counterexample |
| Why is the Poisson error uniform in the field, places, and finite alphabet? | Sections 4.2–4.5 |
| How does one twist give the finite, divisible and crystalline Selmer estimates, and which local costs have to be paid? | Section 5 |
| Which choices of sets, nodes and shifts work in the numerical converse? | Section 6 |
| How is the content of a sum of translated theta sections computed? | Section 7 |
| How can good eigenvalue labels vary across coefficient places? | Section 8 |
| Which exponent and common witnesses suffice for J18? How does the numbered proof reach the five Lean conclusions? | Section 9 |
| What was already repaired, and which checks ran? | Section 10 and the evidence directory |

## Files

- **report.tex**, **ix-links.tex** and **sections/** contain the full audit source.
- **reading-edition/** contains the integrated guide's source, PDF, bibliography, attribution, and inherited source maps. Its new Part VIII and Part IX inputs are in **additions/** and **ninth/**.
- **guide-corrections.patch** applies to the repository root at the audit commit. It reproduces the integrated TeX sources and guide README. The PDF is distributed as a separate file in the reading edition.
- **eighth-addendum/** preserves the existing eighth audit PDF and its TeX sources under their original revision. Its mathematical sections are also integrated in the current reading edition. Its historical checks and evidence are included for reference. Run the replay driver against a pinned original checkout so that scripts with relative paths see the expected layout.
- **checks/** contains four new exact example scripts, the source-tree verifier, and the replay driver.
- **evidence/** contains the source manifest, test output, patch and PDF checks, a line-linked citation ledger, and the edit-level reconciliation with Part VIII.
- **SHA256SUMS** covers the contents of the archive other than the checksum list itself.

## Rebuild the PDFs

From this directory, with TeX Live, latexmk and BibTeX installed, run

    latexmk -pdf -interaction=nonstopmode -halt-on-error report.tex
    latexmk -cd -pdf -interaction=nonstopmode -halt-on-error reading-edition/riemann.tex

The inherited eighth report also builds with latexmk in its own directory.

## Reproduce the checks

For the new finite examples, run

    python3 checks/frequency_checks.py
    python3 checks/spectral_check.py
    python3 checks/selmer_check.py
    python3 checks/shift_and_defect.py

Check the combined guide and Lean input trees against a local ProveIt checkout at the audit commit with

    python3 checks/verify_sources.py /path/to/ProveIt
    python3 checks/replay_checks.py /path/to/ProveIt

The options for the external JustRH source and standalone Lean snippets, and their exact revisions, are in **evidence/verification-scope.txt**. The full Lean project pins 4.35.0. This audit checked the text, import closure, source identities, and finite examples. It did not perform a new full project build, axiom printout, or kernel replay.

The underlying proof is credited to Levent Alpöge with Claude. Vladimir Reshetnikov's guide incorporates Ye Yu's account and Jimmie Adriazola's independent zeta reconstruction. Credits, notices and the CC BY 4.0 terms for the adapted J chapters are preserved under **reading-edition/attribution/**.
