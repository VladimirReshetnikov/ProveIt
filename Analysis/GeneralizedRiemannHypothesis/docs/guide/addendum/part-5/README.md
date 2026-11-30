# Dirichlet GRH and the theta-lift argument

**Open report.pdf** for the 25-page fifth addendum to the ProveIt guide. The archive contains an additive mathematical report, the complete editable TeX, the source-reference index and runnable finite examples. The chapter table in section 13 identifies insertion points in all 31 chapter files.

The report addresses the guide and its first four published addenda at ProveIt commit **cfeb59b7999a65c5467b8a617e92926099450e88**. The named Dirichlet route uses the Lean proof. The independent J2–J18 route has geometric hypotheses at moving mesh points. Section 12 states which of them remain to be proved and which estimates in this report can be used in their place.

## Reading order

- **Sections 1–4** give the level-window calculation, the exceptional-prime transport in Theorem A, the trace and second-moment repairs for Theorem B, and the determinant proof for Theorem C. Section 4.5 corrects the circle-average sentence in Part IV.
- **Sections 5–6** show how the three bounds combine and prove ordinary convergence of the exact prime-count tail using the centered analytic germ.
- **Sections 7–11** give the adelic period height, the portion of the Bessel matrix needed for the filtration, the Galois and Artin arguments for the norm exponent, an integral coefficient extractor, and the exact ray-class obstruction with two examples.
- **Sections 12–13** give the remaining uniform hypotheses, the conditional conclusion of the J route, and the chapter merge table.

## Rebuild

Run from this directory in a standard TeX Live installation with pdfLaTeX, Latin Modern and the packages named in report.tex.

    latexmk -pdf -interaction=nonstopmode -halt-on-error report.tex

Alternatively run pdflatex three times. No network connection, bibliography processor, optional graphics or upstream checkout is required to build the report. All mathematical text is in report.tex and sections/.

## Reproduce the arithmetic checks

    python3 checks/run_examples.py

These four programs use only Python's standard library. They check finite model calculations. The proofs and their mathematical scope are in the report. The per-program outputs and the outputs of the pinned guide's existing tests are under evidence/.

## Verify the source identities

In a local ProveIt clone, let GRH denote the directory Analysis/GeneralizedRiemannHypothesis at the pinned commit. Run from the extracted report directory, replacing the example paths below.

    python3 checks/verify_sources.py /path/to/GRH/docs/guide /path/to/GRH/Lean/grh --git /path/to/ProveIt

The optional --git argument also compares Git's committed subtree objects and complete tracked-file lists with the manifests. Without that argument the verifier checks each expected local file's byte count and Git blob hash, verifies the manuscript's pinned line links, and compares them with the supplied source-location ledger. The two inventory TSVs have no header. Each line gives the Git blob SHA-1, size in bytes, and relative path. The source-locations TSV has a header. It includes repeated citations when they serve different paragraphs. The text of the current guide itself retains links to earlier revisions. Matching its inherited declaration anchors was checked separately on the present source bytes.

The full manifests include PDFs, documentation and package metadata. The Lean source closure is a separate count. The pinned Lean toolchain is v4.35.0 and the Mathlib revision is 56a005855ea17e0b0958f73ec801ae140b0a1679. A module-level import scan and the guide's declaration-anchor tests were rerun. This audit did not perform a fresh build, inspect a local axiom printout, or replay the pinned ProveIt development with a kernel. The package README identifies the upstream readable release and explains how to run those checks on the desired edition.

To repeat the recorded baseline checks using the upstream directories, run these scripts from a ProveIt checkout.

    python3 docs/guide/notes/check_sources.py Lean/grh
    python3 docs/guide/notes/check_examples.py
    python3 docs/guide/notes/check_comparison.py
    python3 docs/guide/addendum/part-3/checks/import_closure.py Lean/grh
    python3 docs/guide/addendum/part-4/checks/run_examples.py
    python3 docs/guide/notes/check_reconstruction.py /path/to/JustRH

In these commands the working directory is Analysis/GeneralizedRiemannHypothesis, and JustRH is at revision c062bca17a28940ea2d203b3c629f784158457ed of jimjamzola/RH-Alpoge-Reconstruction. The 243 declaration anchors and the 186 JustRH anchors belong to the guide's supplied indices. Counts in evidence/source-verification.txt refer instead to the new manuscript's explicit pinned line-range links.

## Sources and credits

The source proof is credited to Levent Alpöge with Claude. The repository credits Claude for the original readable Lean text and documentation. Vladimir Reshetnikov's guide, *Theta lifts and the zeros of Dirichlet L-functions*, draws on Ye Yu's English account. It incorporates Jimmie Adriazola's zeta-specific reconstruction. This addendum supplies new proof insertions and editorial corrections. Source notices are in attribution/. The SHA256SUMS file lists every other file supplied in the archive.

- [Audited ProveIt revision](https://github.com/VladimirReshetnikov/ProveIt/tree/cfeb59b7999a65c5467b8a617e92926099450e88/Analysis/GeneralizedRiemannHypothesis)
- [Readable Lean package and build instructions](https://github.com/VladimirReshetnikov/ProveIt/tree/cfeb59b7999a65c5467b8a617e92926099450e88/Analysis/GeneralizedRiemannHypothesis/Lean/grh)
- [JustRH source revision](https://github.com/jimjamzola/RH-Alpoge-Reconstruction/tree/c062bca17a28940ea2d203b3c629f784158457ed/JustRH)
- [Independent upstream verification record](https://math.mit.edu/~drew/shortgrh/)
