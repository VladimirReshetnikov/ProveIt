# Repairs to the Dirichlet GRH guide

**Start with `report.pdf`.** This 22-page report audits the guide and its addenda at ProveIt commit `e3e0eb6b52a7fbe3a7c9545b91852cf7d5c960a1` (30 November 2026). Its editable source is `report.tex` with the files in `sections/`. The report gives full replacement arguments and identifies the geometric and uniformity assumptions that still occur in the independent zeta reconstruction.

**Read the corrections in context in `edited-guide/riemann.pdf`.** This is the 235-page edited guide, with all its TeX, bibliography and supporting files. Parts I–V of the earlier audits were already in the upstream guide. The full sixth report, including the longer proofs behind its chapter edits, is included in `edited-guide/addendum/part-6/report.pdf` and the adjacent TeX sources. It retains its historical pin. The separate seventh report supplies the extended new arguments and optional stronger bounds. The chapter edits preserve the guide’s original numbering and the coefficient 11 cited from Lean.

## Guide to the report

| Section | Result |
| --- | --- |
| 1 | Exact public theorem, distinct centered prime sums, status of the earlier audits. |
| 2 | Freeness at the enlarged level, exact ramified rank, closure and weight of the exceptional-prime mark. |
| 3 | Selection of translates by their energy on the missing subspace, treatment of rank concentration, improved paper coefficient below 13/2. |
| 4 | Signed critical pairs, three correct exchange characters, factorial recursion at large inert primes, and root normalization of the special coefficient. |
| 5 | Same-column determinant comparison, order of the cutoff choices, detecting quadratic twist, real residues, Landau’s theorem, and reflection. |
| 6 | Forward conductor-one windows in the original archive, explicit cyclic thick sets, direction of centering, and an effective ray-prime bound. |
| 7–8 | Correct component projector and wild relation in the finite-depth class-group test, local signs and a one-prime ray obstruction. |
| 9 | Mean slope of stabilizer invariants, a necessary qualification to J18, and a weaker sufficient base-lattice hypothesis. |
| 10–11 | Survey of all 31 chapters, the common witness still required in J18, source and verification record. |

## Rebuild

A standard TeX Live installation with pdfLaTeX, latexmk, AMS/Latin Modern, mathtools, microtype, fancyhdr, titlesec, enumitem, hyperref and needspace suffices for the audit. The edited guide also uses BibTeX, PGF/TikZ, mathpazo and natbib. From the extracted directory run

    latexmk -pdf -interaction=nonstopmode -halt-on-error report.tex
    cd edited-guide
    latexmk -pdf -interaction=nonstopmode -halt-on-error riemann.tex

The two documents compile independently. The source checkers expect unedited pinned input where indicated. The TeX builds work offline.

## Check or apply the changes to the repository

From a clean checkout of ProveIt at the revision above, run

    git apply --check /absolute/path/to/guide-corrections.patch

Apply it with `git apply /absolute/path/to/guide-corrections.patch` to reproduce the chapter edits, title-page identification and replay-script repair. The patch changes 13 text files. A clean application was checked against the sources used for the supplied PDF. The compiled PDF is supplied separately so the patch is text only. The patch and this archive make no edits to the Lean source package.

## Reproduce the evidence

The finite checks use the standard Python library. The two historical part-4 floating point tests mentioned in the original checks can differ in their last digits between platforms.

    python3 checks/arithmetic_checks.py
    python3 checks/check_theorem_c.py
    python3 checks/moments_and_ray.py
    python3 checks/check_endpoint.py
    lean checks/ScalarBounds.lean

The auxiliary Lean certificate uses only the Lean standard library and was checked with Lean 4.32.0. To verify all 968 input blob identities and 64 explicit ProveIt line citations, use an unedited checkout at the stated revision. Substitute its paths in

    python3 checks/verify_sources.py /path/to/GRH/docs/guide /path/to/GRH/Lean/grh

Here GRH stands for `Analysis/GeneralizedRiemannHypothesis` in the repository. To replay the historical guide anchor, numerical and dependency checks use

    python3 edited-guide/addendum/part-6/checks/replay.py /path/to/GRH/docs/guide /path/to/GRH/Lean/grh --justrh /path/to/RH-Alpoge-Reconstruction/JustRH
    python3 edited-guide/addendum/part-6/checks/examples.py
    lean edited-guide/addendum/part-6/checks/NumericalLemmas.lean

Use JustRH at `c062bca17a28940ea2d203b3c629f784158457ed` for that replay. The original numbered guide pins its declaration index to `efa221e9`. Those 243 anchors were checked against the current source files. The extra endpoint-source verification takes the original Lean repository at `40e56bab026552e089d7afcfeff08d2defb9c005` and the reconstruction manuscript at `b50dae1aa964142b04c11f791812ca7d4962e133`, respectively.

    python3 checks/verify_external.py /path/to/riemann-hypothesis /path/to/RH-Alpoge-Reconstruction/manuscript/sec5_auxiliary.tex

The `evidence/` directory includes blob manifests, cited line identities, test outputs and patch/build records. The root `SHA256SUMS` covers every other file in the archive. Run `sha256sum -c SHA256SUMS` from the extracted top-level directory to verify it.

## Limits and attribution

The direct Dirichlet argument uses the component theorems of the pinned formal development. The sharper selection bound and the J refinements are proved on paper in this report. The audit verifies source identity and calculations, including one small auxiliary Lean certificate. The independent upstream verification record concerns the upstream readable and compact editions. A full kernel replay of the modified ProveIt tree with its prescribed Lean 4.35.0 and Mathlib was not performed.

The underlying proof is credited to Levent Alpöge with Claude. Vladimir Reshetnikov’s guide incorporates Ye Yu’s exposition and adapts Jimmie Adriazola’s zeta reconstruction. The edits are identified by the patch and the dated report. Source notices, licenses and acknowledgments are in `attribution/`.

[Audited project](https://github.com/VladimirReshetnikov/ProveIt/tree/e3e0eb6b52a7fbe3a7c9545b91852cf7d5c960a1/Analysis/GeneralizedRiemannHypothesis) · [Original Lean archive](https://github.com/leanprover-community/riemann-hypothesis/tree/40e56bab026552e089d7afcfeff08d2defb9c005) · [JustRH](https://github.com/jimjamzola/RH-Alpoge-Reconstruction/tree/c062bca17a28940ea2d203b3c629f784158457ed/JustRH) · [Independent upstream verification](https://math.mit.edu/~drew/shortgrh/)
