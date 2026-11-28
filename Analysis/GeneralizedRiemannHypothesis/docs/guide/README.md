# Theta lifts, prime sums, and the critical line

Open **riemann.pdf** for the complete merged exposition. It follows the public Dirichlet half-plane theorem through its arithmetic construction and its analytic conclusion. Adriazola’s zeta-specific calculations are interleaved where they address the corresponding mathematical question. Sections J2–J18 preserve the numbers of the underlying JustRH chapters and the conditional status of the geometric inputs. The other sections follow the pinned ProveIt development, introduce the common normalization and compare the two routes.

## Rebuild the PDF

The main file is **riemann.tex**. Keep it next to **chapters/**, **references.bib**, and **riemann.bbl**. In this directory, with a standard TeX Live distribution including pdfLaTeX, mathpazo, Latin Modern, PGF/TikZ, natbib, and latexmk, run

    latexmk -pdf -interaction=nonstopmode -halt-on-error riemann.tex

The generated bibliography is included. Two or three runs of pdfLaTeX can therefore rebuild the PDF without BibTeX. After editing the bibliography use pdfLaTeX, BibTeX, pdfLaTeX, pdfLaTeX, or use latexmk.

## Consult the sources and reproduce the checks

- **notes/source-map.tsv** indexes 245 Lean declaration locations in 98 files from the ProveIt snapshot. Each entry gives its role, declaration name, file, line, Git blob hash, and immutable link.
- **notes/upstream-comparison.tsv** lists all 803 Lean paths under **src/** in the ProveIt snapshot and the independently checked upstream readable edition at **72fead102f663d5c7a407964a13dc0cf9d977207**. Git blob IDs match for 722 files and differ for 81. The statement and conclusion files (**Statements.lean** and **Main.lean**), toolchain, dependency manifest and challenge file match exactly.
- **notes/reconstruction-map.tsv** gives 186 labeled statements, equations, sections, and other LaTeX anchors across all 18 chapters of the JustRH source. **notes/zeta-concordance.txt** gives a chapter-by-chapter mathematical comparison and the source's own qualifications.
- **notes/check_examples.py** checks the residue fibre, finite Fourier path, elliptic derivatives, rank-one projection, and exceptional-prime exponent. **notes/check_comparison.py** checks the prime-sum centering coefficients, an admissible prime progression, the numerical rank budget and a congruence-depth example. These scripts need only Python 3.9 or later.
- **notes/check_sources.py** and **notes/check_reconstruction.py** check declaration and LaTeX anchors against unaltered source files in the two repositories. Each can be run from any directory.

    python3 notes/check_examples.py
    python3 notes/check_comparison.py
    python3 notes/check_sources.py /path/to/ProveIt/Analysis/GeneralizedRiemannHypothesis/Lean/grh
    python3 notes/check_reconstruction.py /path/to/RH-Alpoge-Reconstruction/JustRH

The expected commits are ProveIt **2e2be247561b157e0c6fe9d2ac061a444865c54b** and RH-Alpoge-Reconstruction **c062bca17a28940ea2d203b3c629f784158457ed**. To obtain only the relevant subdirectories:

    git clone --filter=blob:none --sparse https://github.com/VladimirReshetnikov/ProveIt.git
    git -C ProveIt sparse-checkout set Analysis/GeneralizedRiemannHypothesis/Lean/grh Analysis/GeneralizedRiemannHypothesis/docs/guide
    git -C ProveIt checkout --detach 2e2be247561b157e0c6fe9d2ac061a444865c54b

    git clone --filter=blob:none --sparse https://github.com/jimjamzola/RH-Alpoge-Reconstruction.git
    git -C RH-Alpoge-Reconstruction sparse-checkout set JustRH
    git -C RH-Alpoge-Reconstruction checkout --detach c062bca17a28940ea2d203b3c629f784158457ed

The LaTeX was compiled and its links and examples were checked. The manuscript discusses independent kernel checks of the upstream readable edition at its own revision. A fresh build or kernel replay of the current ProveIt checkout was not part of the checks performed here. The package README in the pinned checkout gives the commands to run it with Lean 4.35.0.

## Sources and credits

The underlying mathematical proof is by Levent Alpöge with Claude. The readable Lean text and documentation credit Claude. Vladimir Reshetnikov’s ProveIt guide, *Theta lifts and the zeros of Dirichlet L-functions*, combines a mathematical guide with Ye Yu’s English account. Jimmie Adriazola’s *On Alpöge’s Proof of the Riemann Hypothesis* supplies the zeta-specific development.

This edition adapts the guide’s explanations of the setup, upper bound, moments, transform, and worked examples. It interleaves the mathematical chapters J2–J18 of Adriazola’s manuscript, revises the framing of the open inputs, clarifies the spacing exponent, and adds a source-based account of the current determinant and zero arguments. The centering identity, matched error calculation, admissible-prime example, and comparison of hypotheses explain the relation between the accounts. Adriazola’s material is licensed under Creative Commons Attribution 4.0. Notices for the ProveIt, Ye Yu, and readable Lean sources, the CC BY 4.0 license and Adriazola’s acknowledgments are included in **attribution/**.

[ProveIt guide](https://github.com/VladimirReshetnikov/ProveIt/tree/2e2be247561b157e0c6fe9d2ac061a444865c54b/Analysis/GeneralizedRiemannHypothesis/docs/guide) · [Readable Lean](https://github.com/VladimirReshetnikov/ProveIt/tree/2e2be247561b157e0c6fe9d2ac061a444865c54b/Analysis/GeneralizedRiemannHypothesis/Lean/grh) · [JustRH](https://github.com/jimjamzola/RH-Alpoge-Reconstruction/tree/c062bca17a28940ea2d203b3c629f784158457ed/JustRH) · [Independent upstream verification record](https://math.mit.edu/~drew/shortgrh/).
