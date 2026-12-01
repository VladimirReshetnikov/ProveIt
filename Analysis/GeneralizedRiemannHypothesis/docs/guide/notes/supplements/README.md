# Checks for the merged corrections

The corrections and supplementary arguments in **riemann.pdf** come from nine mathematical audits of the previous edition of this guide. Their text has been merged into the chapters (see the paragraph *Corrections and supplements in this edition* in the overview, and the last subsection of the concordance chapter). This directory keeps the finite computations, source inventories and verification records that accompanied the nine audits, unchanged, in one subdirectory per audit.

| Directory | Audit baseline | Contents |
| --- | --- | --- |
| **part-1/** | ProveIt `b2958fc80bbc0d9fb4f6095fc160895e4e5d467a` | `checks/examples.py` (valuation identities, splitting cases, the torsion-specialization counterexample, projectors of prescribed congruence depth, the centered zeta observable at twelve arguments); `lean-sources.tsv` (112 declaration links in 58 Lean files with blob identifiers and lines); `guide-map.tsv` (the audit's chapter map); `checks/build_anchors.py` (regenerates the inventory from the audit's TeX sources) |
| **part-2/** | ProveIt `f210fad3baa046a83a7e0590ac5afe2c6a57bb8f` | `checks/check_arithmetic.py`, `theta_checks.py`, `filtered_columns.py`, `local_corrections.py` (orbit linear programs, restricted Hecke indices, generator counts over a ramified DVR, frame and character identities, greedy filtered columns, imprimitive character sums); `checks/results.txt`; `sources.tsv` and `checks/verify_sources.py` (cited targets and their blob identifiers); `checks/upstream-verification.txt` |
| **part-3/** | ProveIt `652f68b2e4333e590876bad2cc22a211264ba23b` | `checks/arithmetic_checks.py`, `geometry_checks.py`, `selmer_profiles.py` (row degrees and signs, local source indices, frame and class-group examples, descent profiles) with `checks/example-results.txt`; `checks/ProfileRank.lean` (the numerical descent on length profiles, checked with Lean 4.32.0, see `profile-verification.txt`); `checks/source_audit.py`, `source-blobs.tsv`, `source-locations.tsv` (916 source paths and every cited line interval); `checks/compare_releases.py`, `upstream-source-delta.tsv`, `release-comparison.txt` (the 526/273/6 recount of the upstream comparison); `checks/import_closure.py`, `import-closure.txt`; `guide-checks.txt`, `verification-context.txt` |
| **part-4/** | ProveIt `1801dbbd85a917c56fc31d484546e773fd6c8866` | `checks/run_examples.py` running `analytic_checks.py`, `frame_energy_checks.py`, `normalization_checks.py`, `transport_checks.py` (a non-perfect integral pairing, the ordinary versus the divided derivative, a rational Hecke matrix, shifted partitions, the primitive Fourier phase, a nonfree self-dual ideal lattice, least-squares comparison of period rows, two tame residue-field cases) with `checks/example-results.txt`; `checks/source-blobs.tsv` and `checks/verify_sources.py` (945 blob identifiers); `checks/baseline-checks.txt`, `source-verification.txt` |
| **part-5/** | ProveIt `cfeb59b7999a65c5467b8a617e92926099450e88` | `checks/run_examples.py` running `arithmetic_examples.py`, `check_geometric.py`, `spectral_checks.py`, `compression_checks.py` (the field discriminant and level window, exceptional-prime transport, trace and common-link counts, the oblique conjugate of an orthogonal projection and the restricted contraction), with outputs in `evidence/arithmetic.txt`, `geometric.txt`, `spectral.txt`, `compression.txt`; `checks/verify_sources.py` with `evidence/guide-blobs.tsv` (151 blobs), `lean-blobs.tsv` (820 blobs) and `source-locations.tsv`; the other `evidence/*.txt` record the reruns of the guide's and earlier audits' checks, the import scan (1,732 edges) and the verification context |
| **part-6/** | ProveIt `30d212aab5bd05fdba328f864339b907886b5841` (the guide with parts 1-4 merged) | `checks/examples.py` (CM-type Frobenius counts, torsion and frame examples and the other finite cases of the sixth audit) with `evidence/new-examples.txt`; `checks/NumericalLemmas.lean` (five auxiliary inequalities, checked with Lean 4.32.0, see `evidence/numerical-lean.txt`); `checks/inventory.py`, `sources.py`, `replay.py` with `evidence/inventory.tsv` (954 blobs), `anchors.tsv` and the check records; `corrections.patch`, the audit's five literal corrections, which have been applied to the chapters (its hunk for this README was superseded) |
| **part-7/** | ProveIt `e3e0eb6b52a7fbe3a7c9545b91852cf7d5c960a1` (the guide with parts 1-5 merged) | `checks/arithmetic_checks.py`, `check_theorem_c.py`, `moments_and_ray.py`, `check_endpoint.py` (regular-representation ranks, a full-mark orbit, the contragredient sign, the three lists of critical pairs, 38,464 cases of the factorial comparison, second-moment and fixed-prime computations) with outputs in `evidence/`; `checks/ScalarBounds.lean` (Lean 4.32.0); `checks/verify_sources.py` and `verify_external.py` (968 blob identities, 64 line citations, the original Lean archive and the reconstruction manuscript); `guide-corrections.patch`, applied where new (its other hunks repeat the sixth audit's edits). The TeX sources of the audit's edited copy of the guide were exactly the patched sources; the copy is not kept |
| **part-8/** | ProveIt `6ca75c758ab6b4e72429a0455f24e1ade77595f4` (the guide with parts 1-6 merged) | `checks/hecke_values.py`, `hyperplane.py`, `ray_and_slopes.py`, `theta_examples.py` (local Hecke factors and the oriented conductor, pointwise hyperplane descent over the field with three elements, the singleton ray moduli at 41 and 281 and integral tensor norms, theta normalization and finite jet bounds) with outputs in `evidence/`; `checks/verify_source.py` (1,132 blob identities and 88 cited source ranges, from `evidence/source-blobs.tsv` and `new-source-citations.tsv`); `guide-corrections.patch`, applied where new (its ports of the seventh audit's edits were already present; its riemann.tex hunks (title page, addition macros, appended seventh-audit proofs), README and overview hunks are specific to the audit's reading edition). The TeX sources of that reading edition were exactly the patched sources; it is not kept, nor is the copy of the seventh audit it carried |
| **part-9/** | ProveIt `1df7b197a34ccc6d42e47bfffd3ddd847afa769f` (the guide with parts 1-7 merged, part 8 still separate) | `checks/frequency_checks.py`, `spectral_check.py`, `selmer_check.py`, `shift_and_defect.py` (the endpoint kernel with H_1=2 and D_1=0, two-chart separation of rationals of bounded height, stationary-frame Gram and compression checks, finite double-coset measures, factorial comparisons, sharp two-column minors and strict torsion cutoffs, cyclic shift averages, the discriminant bound for integral projections, cancellation between theta translates) with outputs in `evidence/test-results.txt`; `checks/verify_sources.py` (1,171 blob identities and the two tree identifiers, from `evidence/source-blobs.tsv`) and `checks/replay_checks.py` (reruns the earlier audits' scripts against a checkout of the baseline); `evidence/ix-citations.tsv` (line-linked citation ledger), `viii-reconciliation.tsv` (each eighth-audit edit against its merged location), `patch-check.txt`, `pdf-check.txt`, `verification-scope.txt`; `guide-corrections.patch`, applied where new (its ports of the eighth audit's edits were already present; its riemann.tex, README, overview and provenance hunks are specific to the audit's reading edition). The TeX sources of that reading edition were exactly the patched sources; it is not kept, nor is the copy of the eighth audit it carried. The report's restatements of the Dirichlet witness and of the passage from the remainder bound to the public theorem (cancellation with coefficient 11, twist selection, Landau's lemma, reflection) were not added, as in the audit's own reading edition: they repeat the comparison and characters chapters |

The subtree `Lean/grh` is identical (tree `34f218717a54dd33ade5eba0883cdaff07d60e27`) at all nine baselines and at the guide's pinned revision `efa221e9`, so the Lean line numbers in these files agree with the links in the PDF.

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
    python3 part-6/checks/examples.py
    lean part-6/checks/NumericalLemmas.lean
    python3 part-7/checks/arithmetic_checks.py
    python3 part-7/checks/check_theorem_c.py
    python3 part-7/checks/moments_and_ray.py
    python3 part-7/checks/check_endpoint.py
    lean part-7/checks/ScalarBounds.lean
    python3 part-8/checks/hecke_values.py
    python3 part-8/checks/hyperplane.py
    python3 part-8/checks/ray_and_slopes.py
    python3 part-8/checks/theta_examples.py
    python3 part-9/checks/frequency_checks.py
    python3 part-9/checks/spectral_check.py
    python3 part-9/checks/selmer_check.py
    python3 part-9/checks/shift_and_defect.py

Their recorded outputs are in `part-2/checks/results.txt`, `part-3/checks/example-results.txt`, `part-4/checks/example-results.txt`, `part-5/evidence/`, `part-6/evidence/`, `part-7/evidence/`, `part-8/evidence/` and `part-9/evidence/test-results.txt`. The part-4 Gaussian tests use truncated floating-point sums, so their residuals (of order 1e-16) can differ in the last digits between platforms.

## Source verifiers

The source verifiers read Git objects at the audits' pinned revisions, where the audits' own TeX sources still exist under `docs/guide/addendum/`. They need a ProveIt clone containing those commits and, for some of them, the other repositories named in their usage text.

    python3 part-2/checks/verify_sources.py /path/to/ProveIt /path/to/riemann-hypothesis /path/to/RH-Alpoge-Reconstruction
    python3 part-3/checks/source_audit.py /path/to/ProveIt
    python3 part-3/checks/import_closure.py /path/to/ProveIt/Analysis/GeneralizedRiemannHypothesis/Lean/grh
    python3 part-3/checks/compare_releases.py --guide-table ../upstream-comparison.tsv
    python3 part-4/checks/verify_sources.py /path/to/ProveIt/Analysis/GeneralizedRiemannHypothesis --git /path/to/ProveIt
    python3 part-5/checks/verify_sources.py /path/to/GRH/docs/guide /path/to/GRH/Lean/grh --git /path/to/ProveIt
    python3 part-6/checks/inventory.py /path/to/ProveIt --justrh-repo /path/to/RH-Alpoge-Reconstruction
    python3 part-6/checks/sources.py --repo /path/to/ProveIt
    python3 part-7/checks/verify_sources.py /path/to/GRH/docs/guide /path/to/GRH/Lean/grh
    python3 part-7/checks/verify_external.py /path/to/riemann-hypothesis /path/to/RH-Alpoge-Reconstruction/manuscript/sec5_auxiliary.tex
    python3 part-8/checks/verify_source.py /path/to/ProveIt-at-6ca75c758a
    python3 part-9/checks/verify_sources.py /path/to/GRH-at-1df7b197
    python3 part-9/checks/replay_checks.py /path/to/ProveIt-at-1df7b197
    python3 part-6/checks/replay.py /path/to/GRH/docs/guide /path/to/GRH/Lean/grh --justrh /path/to/RH-Alpoge-Reconstruction/JustRH

`part-1/checks/build_anchors.py` regenerated the first audit's citation index from its TeX sections; run it in a checkout of `b2958fc8`. The part-4 to part-7 verifiers expect the working files of revisions `1801dbbd85`, `cfeb59b799`, `30d212aab5` and `e3e0eb6b52` respectively (GRH denotes `Analysis/GeneralizedRiemannHypothesis`). The part-7 source verifier also rebuilds its citation list from the audit's own TeX sections, which are no longer in this directory; run it from a copy of `docs/guide/addendum/part-7` taken at commit `6ca75c758a`. None of the nine audits performed a fresh Lean build or kernel replay of the ProveIt package.
