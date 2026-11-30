# Revised reading edition, eighth audit

Open **riemann.pdf** for the integrated guide. This reading edition is based on
ProveIt commit **6ca75c758ab6b4e72429a0455f24e1ade77595f4**. It preserves the six
audits merged into the main chapters, ports the remaining chapter corrections
of the seventh addendum, and adds six mathematical sections on the vacuum,
first descent, Hecke value and height, finite jets, self-dual coefficients, and
the J17 ray obstruction. The longer mathematical proofs from Part VII are
collected in the final part. Their links retain the earlier revision for
which they were written. Original chapter numbers are preserved. The
interactive source links in newly written material point to immutable commits.

The separate **report.pdf** one directory above records the new findings,
verification level, and outstanding J18 hypotheses. The original source
description below documents the six-audit baseline and its own revision.
The chapter changes in this reading edition are identified by the patch
at the root of the archive.

# Theta lifts, prime sums, and the critical line

Open **riemann.pdf** for the complete merged exposition. It follows the public Dirichlet half-plane theorem through its arithmetic construction and its analytic conclusion. Adriazola’s zeta-specific calculations are interleaved where they address the corresponding mathematical question. Sections J2–J18 preserve the numbers of the underlying JustRH chapters and the conditional status of the geometric inputs. The other sections follow the pinned ProveIt development, introduce the common normalization and compare the two routes.

This edition incorporates six mathematical audits of the previous one. Statements that were wrong as printed, and steps that were not justified, are corrected where they stand: among them the summation range of the first near-isometry estimate in Theorem B, missing hypotheses of the exchange theorem and of simultaneous specialization, the Selmer induction, the basis completion, the justification of the ordinary prime deficit in the worked examples, the derivative orders and determinant exponent of the J lifts, the hypothesis list of the concordance, and the upstream comparison tally. Hypothesis J15.5 is now a theorem for the standard genus. The longer arguments follow as further subsections at the end of the chapter they concern, each opening with a note naming the passage it supplements, so the J numbers and the numbers of existing results are unchanged. The overview chapter lists the corrections, and the last subsection of the concordance records their sources and checks. The finite checks that accompanied the audits are in **notes/supplements/**.

## Rebuild the PDF

The main file is **riemann.tex**. Keep it next to **chapters/** and **references.bib**. In this directory, with a TeX Live or MiKTeX distribution including pdfLaTeX, BibTeX, mathpazo, Latin Modern, PGF/TikZ, natbib, and latexmk, run

    latexmk -pdf -interaction=nonstopmode -halt-on-error riemann.tex

latexmk runs BibTeX and repeats pdfLaTeX as often as needed. Without latexmk use pdfLaTeX, BibTeX, pdfLaTeX, pdfLaTeX. The build writes its auxiliary files, among them **riemann.bbl**, next to the source; they are not kept in the repository.

## Consult the sources and reproduce the checks

- **notes/source-map.tsv** indexes 243 Lean declaration locations in 99 files from the ProveIt snapshot. Each entry gives its role, declaration name, file, line, Git blob hash, and immutable link.
- **notes/upstream-comparison.tsv** lists all 805 Lean paths under **src/** in the ProveIt snapshot, each with the Git blob ID of the same path in the independently checked upstream readable edition at **72fead102f663d5c7a407964a13dc0cf9d977207**. The blob IDs match for 526 files and differ for 273; six files have no upstream counterpart, and four upstream files are no longer present. The statement and conclusion files (**Statements.lean** and **Main.lean**), toolchain, dependency manifest and challenge file match exactly.
- **notes/reconstruction-map.tsv** gives 186 labeled statements, equations, sections, and other LaTeX anchors across all 18 chapters of the JustRH source. **notes/zeta-concordance.txt** gives a chapter-by-chapter mathematical comparison and the source's own qualifications.
- **notes/check_examples.py** checks the residue fibre, finite Fourier path, elliptic derivatives, rank-one projection, and exceptional-prime exponent. **notes/check_comparison.py** checks the prime-sum centering coefficients, an admissible prime progression, the numerical rank budget and a congruence-depth example. These scripts need only Python 3.9 or later.
- **notes/check_sources.py** and **notes/check_reconstruction.py** check declaration and LaTeX anchors against unaltered source files in the two repositories. Each can be run from any directory.
- **notes/repin.py** moves the guide to a later ProveIt revision. It relocates the rows of the declaration index and the line anchors in the chapters, recomputes the comparison table, and replaces the revision in the files that quote it. It does not edit prose: passages describing declarations that have changed still have to be revised by hand. It keeps line ranges (`\srcrange`) into unchanged files and stops with a list if a range points into a changed file.
- **notes/supplements/** holds the finite checks, source inventories and verification records of the six audits merged into this edition, one subdirectory per audit; its README gives the commands.

    python3 notes/check_examples.py
    python3 notes/check_comparison.py
    python3 notes/check_sources.py /path/to/ProveIt/Analysis/GeneralizedRiemannHypothesis/Lean/grh
    python3 notes/check_reconstruction.py /path/to/RH-Alpoge-Reconstruction/JustRH

The expected commits are ProveIt **efa221e9a87d17e26668cf109a4473a947c89824** and RH-Alpoge-Reconstruction **c062bca17a28940ea2d203b3c629f784158457ed**. To obtain only the relevant subdirectories:

    git clone --filter=blob:none --sparse https://github.com/VladimirReshetnikov/ProveIt.git
    git -C ProveIt sparse-checkout set Analysis/GeneralizedRiemannHypothesis/Lean/grh Analysis/GeneralizedRiemannHypothesis/docs/guide
    git -C ProveIt checkout --detach efa221e9a87d17e26668cf109a4473a947c89824

    git clone --filter=blob:none --sparse https://github.com/jimjamzola/RH-Alpoge-Reconstruction.git
    git -C RH-Alpoge-Reconstruction sparse-checkout set JustRH
    git -C RH-Alpoge-Reconstruction checkout --detach c062bca17a28940ea2d203b3c629f784158457ed

The LaTeX was compiled and its links and examples were checked. The manuscript discusses independent kernel checks of the upstream readable edition at its own revision. A fresh build or kernel replay of the current ProveIt checkout was not part of the checks performed here. The package README in the pinned checkout gives the commands to run it with Lean 4.35.0.

## Sources and credits

The underlying mathematical proof is by Levent Alpöge with Claude. The readable Lean text and documentation credit Claude. Vladimir Reshetnikov’s ProveIt guide, *Theta lifts and the zeros of Dirichlet L-functions*, combines a mathematical guide with Ye Yu’s English account. Jimmie Adriazola’s *On Alpöge’s Proof of the Riemann Hypothesis* supplies the zeta-specific development.

This edition adapts the guide’s explanations of the setup, upper bound, moments, transform, and worked examples. It interleaves the mathematical chapters J2–J18 of Adriazola’s manuscript, revises the framing of the open inputs, uses one notation for both routes (the symbols that differ from the sources are listed at the end of the concordance chapter), clarifies the spacing exponent, and adds a source-based account of the current determinant and zero arguments. The centering identity, matched error calculation, admissible-prime example, and comparison of hypotheses explain the relation between the accounts. Adriazola’s material is licensed under Creative Commons Attribution 4.0. Notices for the ProveIt, Ye Yu, and readable Lean sources, the CC BY 4.0 license and Adriazola’s acknowledgments are included in **attribution/**.

[ProveIt guide](https://github.com/VladimirReshetnikov/ProveIt/tree/efa221e9a87d17e26668cf109a4473a947c89824/Analysis/GeneralizedRiemannHypothesis/docs/guide) · [Readable Lean](https://github.com/VladimirReshetnikov/ProveIt/tree/efa221e9a87d17e26668cf109a4473a947c89824/Analysis/GeneralizedRiemannHypothesis/Lean/grh) · [JustRH](https://github.com/jimjamzola/RH-Alpoge-Reconstruction/tree/c062bca17a28940ea2d203b3c629f784158457ed/JustRH) · [Independent upstream verification record](https://math.mit.edu/~drew/shortgrh/).
