# Checks for the merged corrections

The corrections and supplementary arguments in **riemann.pdf** come from five mathematical audits of the previous edition of this guide. Their text has been merged into the chapters (see the paragraph *Corrections and supplements in this edition* in the overview, and the last subsection of the concordance chapter). This directory keeps the finite computations, source inventories and verification records that accompanied the five audits, unchanged, in one subdirectory per audit.

| Directory | Audit baseline | Contents |
| --- | --- | --- |
| **part-1/** | ProveIt `b2958fc80bbc0d9fb4f6095fc160895e4e5d467a` | `checks/examples.py` (valuation identities, splitting cases, the torsion-specialization counterexample, projectors of prescribed congruence depth, the centered zeta observable at twelve arguments); `lean-sources.tsv` (112 declaration links in 58 Lean files with blob identifiers and lines); `guide-map.tsv` (the audit's chapter map); `checks/build_anchors.py` (regenerates the inventory from the audit's TeX sources) |
| **part-2/** | ProveIt `f210fad3baa046a83a7e0590ac5afe2c6a57bb8f` | `checks/check_arithmetic.py`, `theta_checks.py`, `filtered_columns.py`, `local_corrections.py` (orbit linear programs, restricted Hecke indices, generator counts over a ramified DVR, frame and character identities, greedy filtered columns, imprimitive character sums); `checks/results.txt`; `sources.tsv` and `checks/verify_sources.py` (cited targets and their blob identifiers); `checks/upstream-verification.txt` |
| **part-3/** | ProveIt `652f68b2e4333e590876bad2cc22a211264ba23b` | `checks/arithmetic_checks.py`, `geometry_checks.py`, `selmer_profiles.py` (row degrees and signs, local source indices, frame and class-group examples, descent profiles) with `checks/example-results.txt`; `checks/ProfileRank.lean` (the numerical descent on length profiles, checked with Lean 4.32.0, see `profile-verification.txt`); `checks/source_audit.py`, `source-blobs.tsv`, `source-locations.tsv` (916 source paths and every cited line interval); `checks/compare_releases.py`, `upstream-source-delta.tsv`, `release-comparison.txt` (the 526/273/6 recount of the upstream comparison); `checks/import_closure.py`, `import-closure.txt`; `guide-checks.txt`, `verification-context.txt` |
| **part-4/** | ProveIt `1801dbbd85a917c56fc31d484546e773fd6c8866` | `checks/run_examples.py` running `analytic_checks.py`, `frame_energy_checks.py`, `normalization_checks.py`, `transport_checks.py` (a non-perfect integral pairing, the ordinary versus the divided derivative, a rational Hecke matrix, shifted partitions, the primitive Fourier phase, a nonfree self-dual ideal lattice, least-squares comparison of period rows, two tame residue-field cases) with `checks/example-results.txt`; `checks/source-blobs.tsv` and `checks/verify_sources.py` (945 blob identifiers); `checks/baseline-checks.txt`, `source-verification.txt` |
| **part-5/** | ProveIt `cfeb59b7999a65c5467b8a617e92926099450e88` | `checks/run_examples.py` running `arithmetic_examples.py`, `check_geometric.py`, `spectral_checks.py`, `compression_checks.py` (the field discriminant and level window, exceptional-prime transport, trace and common-link counts, the oblique conjugate of an orthogonal projection and the restricted contraction), with outputs in `evidence/arithmetic.txt`, `geometric.txt`, `spectral.txt`, `compression.txt`; `checks/verify_sources.py` with `evidence/guide-blobs.tsv` (151 blobs), `lean-blobs.tsv` (820 blobs) and `source-locations.tsv`; the other `evidence/*.txt` record the reruns of the guide's and earlier audits' checks, the import scan (1,732 edges) and the verification context |

The subtree `Lean/grh` is identical (tree `34f218717a54dd33ade5eba0883cdaff07d60e27`) at all five baselines and at the guide's pinned revision `efa221e9`, so the Lean line numbers in these files agree with the links in the PDF.

## Running the finite checks

These need Python 3.9 or later and only the standard library. Run them from this directory.

    python3 part-1/checks/examples.py
    python3 part-2/checks/check_arithmetic.py
    python3 part-2/checks/theta_checks.py
    python3 part-2/checks/filtered_columns.py
    python3 part-2/checks/local_corrections.py
    python3 part-3/checks/arithmetic_checks.py
    python3 part-3/checks/geometry_checks.py
    python3 part-3/checks/selmer_profiles.py
    lean part-3/checks/ProfileRank.lean
    cd part-4 && python3 checks/run_examples.py && cd ..
    python3 part-5/checks/run_examples.py

Their recorded outputs are in `part-2/checks/results.txt`, `part-3/checks/example-results.txt`, `part-4/checks/example-results.txt` and `part-5/evidence/`. The part-4 Gaussian tests use truncated floating-point sums, so their residuals (of order 1e-16) can differ in the last digits between platforms.

## Source verifiers

The source verifiers read Git objects at the audits' pinned revisions, where the audits' own TeX sources still exist under `docs/guide/addendum/`. They need a ProveIt clone containing those commits and, for some of them, the other repositories named in their usage text.

    python3 part-2/checks/verify_sources.py /path/to/ProveIt /path/to/riemann-hypothesis /path/to/RH-Alpoge-Reconstruction
    python3 part-3/checks/source_audit.py /path/to/ProveIt
    python3 part-3/checks/import_closure.py /path/to/ProveIt/Analysis/GeneralizedRiemannHypothesis/Lean/grh
    python3 part-3/checks/compare_releases.py --guide-table ../upstream-comparison.tsv
    python3 part-4/checks/verify_sources.py /path/to/ProveIt/Analysis/GeneralizedRiemannHypothesis --git /path/to/ProveIt
    python3 part-5/checks/verify_sources.py /path/to/GRH/docs/guide /path/to/GRH/Lean/grh --git /path/to/ProveIt

`part-1/checks/build_anchors.py` regenerated the first audit's citation index from its TeX sections; run it in a checkout of `b2958fc8`. The part-4 and part-5 verifiers expect the working files of revisions `1801dbbd85` and `cfeb59b799` respectively (GRH denotes `Analysis/GeneralizedRiemannHypothesis`). None of the five audits performed a fresh Lean build or kernel replay of the ProveIt package.

## Sixth audit in this edited guide

The full sixth audit is in `../../addendum/part-6/report.pdf`. Its chapter errata are incorporated in this edited guide. The current fifth-audit replay is `part-5/checks/run_examples.py`. The remaining arguments in the sixth report should be read with their corresponding chapters.
