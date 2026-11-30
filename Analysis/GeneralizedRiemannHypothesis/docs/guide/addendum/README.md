# A reader’s addendum to the ProveIt guide to Dirichlet GRH

Open **addendum.pdf** for the full document. Its table of contents, numbered cross-references, chapter references, and individual Lean declarations are clickable. The companion targets the guide as it stood on 30 November 2026.

## Finding a correction

| Question | Addendum |
| --- | --- |
| Which primes can contribute, and what cancels between the two cutoffs? | §1 |
| How are the periods, jets, rescaled seesaw maps, and integral short columns identified? | §§2–5 |
| Why does the whole-group estimate printed in the rank chapter fail, and which restricted estimate works? | §6 |
| What ensures nonvanishing of the chain determinants before division? What are the missing uniqueness and radius conditions? | §7 |
| How are the distant cutoff, varying-modulus primes, and zero-detecting twist chosen? | §§8–10 |
| What does the public zeta conclusion imply for the J2 and J6 observable? | §11 |
| Which mass formula closes J15.5, including at 2? | §12 |
| What can be proved about J8 normalization, J17 projection indices, maximal slopes and the shared-frame index? | §§13–16 |
| Which geometric inputs and mesh estimates remain for the independent J argument? | §17 |
| What was checked, and against which revision? | §18 |

The treatment of the zeta reconstruction records both proved statements and implications retaining specific assumptions. In particular, §§14 and 16 specify which coefficient model and which family of primes their bounds use. The public Dirichlet theorem appears as an input to the analytic implication in §11.

## Files

- **addendum.tex** is the master file. **sections/** contains the editable mathematical text.
- **lean-links.tex** is a generated TeX include. It ships ready to compile.
- **lean-sources.tsv** lists 112 distinct declaration links in 58 Lean files with source blob identifiers, physical lines, immutable URLs, and citing sections.
- **guide-map.tsv** maps all 31 chapters in the guide to their treatment and companion files. It distinguishes an existing argument used as an input from a correction or a new proof.
- **checks/build_anchors.py** regenerates or verifies the declaration inventory. **checks/examples.py** runs independent small examples.
- **SHA256SUMS** gives the SHA-256 digests of all other files in this package.

## Building the PDF

From this directory, run the following with a normal TeX Live installation containing pdfLaTeX, Latin Modern, AMS math and theorem packages, geometry, microtype, booktabs, longtable, tabularx, enumitem, titlesec, fancyhdr, hyperref and xurl.

    latexmk -pdf -interaction=nonstopmode -halt-on-error addendum.tex

Alternatively run the following command three times, or until LaTeX no longer requests another pass.

    pdflatex -interaction=nonstopmode -halt-on-error addendum.tex

The checked-in include contains all Lean links. Typesetting works offline and requires neither the Lean checkout nor a bibliography processor. Link targets can be opened online.

## Reproducing the checks

The following commands use Python 3.10 or later. Start in the extracted archive directory.

    python3 checks/examples.py
    sha256sum -c SHA256SUMS

The first command checks elementary valuation identities and splitting cases, the torsion-specialization counterexample, projectors with prescribed congruence depth, and the centered zeta observable at twelve arguments. Only the last check uses floating point. These checks illustrate the arguments in the text.

To check the pinned source anchors, obtain the two relevant subtrees in a separate checkout, then point the script to the Lean package.

    git clone --filter=blob:none --sparse https://github.com/VladimirReshetnikov/ProveIt.git ../ProveIt
    git -C ../ProveIt sparse-checkout set Analysis/GeneralizedRiemannHypothesis/Lean/grh Analysis/GeneralizedRiemannHypothesis/docs/guide
    git -C ../ProveIt checkout --detach b2958fc80bbc0d9fb4f6095fc160895e4e5d467a
    python3 checks/build_anchors.py ../ProveIt/Analysis/GeneralizedRiemannHypothesis/Lean/grh --check

Running the last command without the check flag updates the two generated index files after a TeX edit. The distributable PDF and its source archive can be built independently of that operation. The guide’s own original declaration check is available in the repository.

    cd ../ProveIt/Analysis/GeneralizedRiemannHypothesis
    python3 docs/guide/notes/check_sources.py Lean/grh
    python3 docs/guide/notes/check_examples.py
    python3 docs/guide/notes/check_comparison.py

The guide's checker matches 243 declarations in 99 source files at its original pin, efa221e9a87d17e26668cf109a4473a947c89824. The entire Lean/grh tree is identical at the two revisions, with tree ID 34f218717a54dd33ade5eba0883cdaff07d60e27. This audit examined the sources and reran the stated checks. A fresh Lean compilation or kernel replay of this checkout was outside the work performed. The guide's attribution file and §18 give the sources and the scope of the independent upstream verification record.
