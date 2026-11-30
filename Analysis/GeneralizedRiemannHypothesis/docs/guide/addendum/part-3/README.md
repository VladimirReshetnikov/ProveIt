# A mathematical audit of the ProveIt guide to Dirichlet GRH

Open **report.pdf** to read the 27-page report. The text treats the 31 guide chapters together with the two published addenda at ProveIt commit `652f68b2e4333e590876bad2cc22a211264ba23b`. It distinguishes the Dirichlet proof in the readable Lean package from the independent zeta reconstruction in chapters J2–J18.

## Reading and editing

| Report sections | Contents |
| --- | --- |
| 1 | Public statements, proof dependencies, corrected comparison with the verified upstream release |
| 2–4 | Exchange hypotheses and Gram recursion, two-precision Selmer descent, full five-term denominator estimate |
| 5 | Direct ordinary-prime deficit from the Mellin transform, with the nonreal residue constant |
| 6–7 | J7/J11/J16 sign and degree discrepancies, two weight conventions, effects on the estimates, rank-sensitive source indices |
| 8–9 | Frames on the standard fractional trace lattice, Frobenius coupling, finite jet losses, generator-prime class groups |
| 10–11 | The exact outstanding uniform hypothesis and a chapter-by-chapter placement map |

The master file is **report.tex**. Keep it next to **sections/**. It builds independently of the source repositories with pdfLaTeX and standard TeX Live packages. The PDF contains clickable source links. **checks/source-locations.tsv** also gives the source and line interval for every inline ProveIt line citation.

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error report.tex
```

Alternatively, run `pdflatex -halt-on-error report.tex` three times. No bibliography processor is required.

## Reproduce the checks

The finite computations and the internal tree-hash reconstruction need Python 3.9 or later and its standard library. Run the commands from the extracted archive directory.

```sh
python3 checks/arithmetic_checks.py
python3 checks/geometry_checks.py
python3 checks/selmer_profiles.py
python3 checks/compare_releases.py
```

The first three scripts check the row degrees and signs, local source-index examples, the frame and class-group examples, and the descent profiles. **checks/example-results.txt** records their output. With a Git checkout containing the pinned revision, one can also verify the entire source inventory and all line references.

```sh
python3 checks/source_audit.py /path/to/ProveIt --tex report.tex sections
```

The default mode uses the commit's Git objects, including both addenda. It works without checking out that revision if its objects are available locally. **checks/source-blobs.tsv** lists the 916 source paths, Git modes and object IDs. **checks/source-verification.txt** records the completed check.

For the next two commands use working-tree files from the pinned revision.

```sh
grh_dir=/path/to/ProveIt/Analysis/GeneralizedRiemannHypothesis
python3 checks/import_closure.py "$grh_dir/Lean/grh"
python3 checks/compare_releases.py --guide-table "$grh_dir/docs/guide/notes/upstream-comparison.tsv"
```

**checks/upstream-source-delta.tsv** contains the differences needed to reconstruct the readable upstream source tree. **checks/release-comparison.txt**, **checks/import-closure.txt**, **checks/guide-checks.txt** and **checks/verification-context.txt** explain the results and scope of the source checks. A module import graph describes which files are imported. Declaration-level axiom dependencies require elaboration or analysis of checked exports.

## Lean checks

**checks/ProfileRank.lean** is a self-contained proof of the numerical descent on length profiles. The run recorded in **checks/profile-verification.txt** used Lean 4.32.0. Reproduce it with:

```sh
lean checks/ProfileRank.lean
```

The full local GRH package pins Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The following are the package's reproduction commands for a suitably equipped checkout. A complete kernel replay of that package was not performed in preparing this report.

```sh
cd /path/to/ProveIt/Analysis/GeneralizedRiemannHypothesis/Lean/grh
lake exe cache get
lake build
lake env lean scripts/PrintAxioms.lean
lake env leanchecker Main
```

The published independent verification of the shorter upstream edition applies to `lsernau/grh-lean` at `72fead102f663d5c7a407964a13dc0cf9d977207`. [Verification record](https://klein.mit.edu/~drew/shortgrh/).

**SHA256SUMS** covers the PDF, TeX sources, this README, and every included check and result file. From inside the extracted directory, run `sha256sum -c SHA256SUMS`.
