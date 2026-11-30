# Gaps and repairs in the Dirichlet GRH guide

Open **report.pdf** for the mathematical audit. The editable manuscript consists of **report.tex** and **sections/**. It is an additive report on ProveIt at **30d212aab5bd05fdba328f864339b907886b5841**, including Parts I–IV already merged and the separate Part V. The chapter index covers all 31 TeX chapter files in guide build order.

## Reading the conclusions

- Sections 2–5 repair passages in the numbered Dirichlet argument. They address the good projector and precision in Theorem A, rescaling, the summation over rational translates and the singular equal-link case in B, and the period needed in C.
- Section 6 gives a counterexample to the local scope of the J11 frame formula, a corrected formula, a torsion-value test conditional on integral frame comparison, and a way to count class-dependent losses on an actual Hecke composite.
- Sections 7–9 treat the strict generator-prime groups, two quantitative ranges singled out in J17, and the conjugate-pair obstruction to using a ray eigenspace to exclude a residual summand. Section 8 checks the coefficient in the quadratic estimate. The enlargement in Section 7 uses an explicitly identified preprint.
- Sections 10–12 give the two final deductions, the remaining simultaneous conditions for the independent zeta construction, coverage, primary references, and the verification record.

The archive also contains **corrections.patch** for five literal changes or groups of changes in the guide. The extended replacement proofs and chapter-by-chapter placement are in the report. No change to the Lean package is proposed.

## Build the report

Use a TeX Live installation with pdfLaTeX, Latin Modern, the AMS packages, mathtools, microtype, hyperref, enumitem, titlesec, longtable, fancyhdr and the standard LaTeX tools. From the extracted directory run

    latexmk -pdf -interaction=nonstopmode -halt-on-error report.tex

Alternatively run pdflatex three times. Building this document requires no network, bibliography processor or GRH checkout.

## Reproduce the checks

With Python 3.9 or newer run the exact finite examples. With Lean and its standard library available, check the five standalone arithmetic assertions.

    python3 checks/examples.py
    lean checks/NumericalLemmas.lean

The small standalone Lean file was tested with Lean 4.32.0. The GRH source package specifies Lean 4.35.0 and Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. A fresh kernel replay of the ProveIt GRH tree was outside this audit. The verification website below records separate upstream checks.

To reproduce the source checks, obtain the two indicated checkouts and substitute their absolute paths below. A sparse clone is sufficient if Git can materialize the relevant objects.

    git clone --filter=blob:none --sparse https://github.com/VladimirReshetnikov/ProveIt.git
    git -C ProveIt sparse-checkout set Analysis/GeneralizedRiemannHypothesis/docs/guide Analysis/GeneralizedRiemannHypothesis/Lean/grh
    git -C ProveIt checkout --detach 30d212aab5bd05fdba328f864339b907886b5841

    git clone --filter=blob:none --sparse https://github.com/jimjamzola/RH-Alpoge-Reconstruction.git
    git -C RH-Alpoge-Reconstruction sparse-checkout set JustRH
    git -C RH-Alpoge-Reconstruction checkout --detach c062bca17a28940ea2d203b3c629f784158457ed

    python3 checks/inventory.py /path/to/ProveIt --justrh-repo /path/to/RH-Alpoge-Reconstruction
    python3 checks/sources.py --repo /path/to/ProveIt
    python3 checks/replay.py /path/to/GRH/docs/guide /path/to/GRH/Lean/grh --justrh /path/to/RH-Alpoge-Reconstruction/JustRH

Here GRH stands for the directory Analysis/GeneralizedRiemannHypothesis inside ProveIt. The inventory covers all 954 committed guide and package blobs. The line-range manifest covers explicit source ranges in the report, with repeated citations counted individually. Its SHA-256 column is computed from the exact selected lines with their original endings. The guide's older indices and computations are checked separately by the replay script. The scripts do not need any artifacts from earlier audit archives.

To verify the proposed textual errata without editing the source checkout, run

    git -C /path/to/ProveIt apply --check /absolute/path/to/corrections.patch

To reproduce the patched guide build, use a clean pinned worktree, apply the patch there, then run the guide's own latexmk command in docs/guide. The report and the original guide have independent LaTeX build roots. The audit includes the check outputs and the patch build record in **evidence/**. The file **SHA256SUMS** covers every other archive member.

## Sources and credits

- [Audited guide and addenda](https://github.com/VladimirReshetnikov/ProveIt/tree/30d212aab5bd05fdba328f864339b907886b5841/Analysis/GeneralizedRiemannHypothesis/docs/guide)
- [Audited Lean package](https://github.com/VladimirReshetnikov/ProveIt/tree/30d212aab5bd05fdba328f864339b907886b5841/Analysis/GeneralizedRiemannHypothesis/Lean/grh)
- [Jimmie Adriazola's reconstruction and research notes](https://github.com/jimjamzola/RH-Alpoge-Reconstruction/tree/c062bca17a28940ea2d203b3c629f784158457ed/JustRH)
- [Andrew Sutherland's upstream verification record](https://math.mit.edu/~drew/shortgrh/)

The project credits Levent Alpöge with Claude for the source proof and Claude for the readable Lean text. Vladimir Reshetnikov's ProveIt guide incorporates Ye Yu's English account and adapts Jimmie Adriazola's zeta reconstruction, released under CC BY 4.0. This report adds proof insertions, examples, qualifications and corrected local and quantitative statements. The archive preserves the guide's notices under **attribution/**.
