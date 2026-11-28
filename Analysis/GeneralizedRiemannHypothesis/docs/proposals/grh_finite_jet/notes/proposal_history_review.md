# Expanded live and historical exclusion audit

**Final supplement:** `final_freshness.md` and `final_freshness.json` extend
this audit through the single bounded final check at
`ca29a241d168a0d21097271e0d0fcf95d6d877d1` (observed 2026-11-28 20:00:07
UTC). Six further folders were added, making the historical union 46;
the final tree has 14 folders. No additional overlap with the recommended
finite-jet selector was found. The mechanism TSV has been expanded to 46 rows.

## What changed at final review

The initial source analysis was pinned to
`76ce887a3a010b572d8b4c00cc99f3ecbd3ec2bf`, where the proposal directory had
18 children. A final live comparison found 19 directories at
`e091e5131af582af7dcc6f0ed4c9367f0569c6cc`. Eight of these were absent from
the initial snapshot. Their reports cite another 32-directory snapshot,
`6e1b236f34f7840c014fac93343746acfa69223b`.

The union of these three Git-tree inventories has **40 distinct proposal
folder names**. `current_historical_exclusions.tsv` records every one, its
snapshot membership, principal report and occupied mathematical mechanisms.
`proposal_history_decisions.json` records the tree objects and available
commit messages. Three still older, catalogued packages are conservatively
excluded as well: `grh-class-count-finite-quotient`,
`rh_two_order_tests_proposal`, and `robust_theta_labels`.

Removed folders cannot be treated as fresh territory. The repository has
retired proposals both after integrating useful parts and after comparing
complete alternatives and retaining the shorter existing implementation.

## Two candidate ideas withdrawn

### Canonical negative frame and bordered Hua integral

The full historical report
`grh_canonical_frame_proposal/grh_canonical_frame/canonical_frame.tex`, at
`6e1b236f34f7840c014fac93343746acfa69223b`, contains the same canonical
unnormalized negative frame, positive Gram matrix, bordered determinant
integral, two-sided Jacobian explanation, direct Sylvester adapter to the
existing Hua theorem, determinant Cauchy–Schwarz bound, lower-floor equality,
top-floor Bessel-length inequality, and identical final majorant constant.
It also identifies the same sole-caller triangular helper. The full primary
report was read during this correction.

The independently reviewed historical
`grh_trace_hua_simplification_2026-11-27` gives the same local replacement,
including its direct existing-Hua adapter. Its separate finite spectral
trace recommendation is also occupied.

Consequently our earlier canonical-frame note is **withdrawn as a new
proposal**. Its exact finite checks still test correct identities, but do
not establish novelty or an implementation advantage.

### Favorable remote cutoff by a fixed-rate Gamma average

The live `grh_adaptive_far_cutoff/report.tex` contains the exact signed
combination, fixed-rate Gamma concentration, local Laplace continuation,
freezing of the sparse-place coefficient before choosing the remote cutoff,
and rounding step. The analytic team read that report directly. Our
independent draft of this route is therefore also **withdrawn as new**.

## Why the historical canonical report was retired

The commit message at
`79ebe6d5714d9812356e7f075d9fc9d7e8f5ff2b` reports a concrete package
comparison. The direct determinant reduction had already been implemented
in `7d48b9ff50`. A fully written positive-Gram bordered-Hua version then
preserved both floors and the old majorant, but removed only 37 physical
lines while adding 19 indexed code lines. The majorant body lost eight
code lines, while its project-local dependency closure grew from 392 to
402 constants and from 20 to 24 modules. The general integral had one
consumer. The author therefore kept the shorter normalized-integral route
and removed the report directory.

Commit `71e03400cbb5569465628e00599847bae53aca88` records the same Hua
decision when retiring the trace/Hua package. It also reports that
`68a437cca4` had implemented the finite spectral trace criterion in its
actual two adelic consumers. These are repository-authored comparison
results, not new independent build results from this analysis.

This rules out presenting a renamed canonical-frame adapter, a different
Schur-complement order, or the optional sharper Hua constant as a new
simplification. Any further recommendation must change the mathematical
contract or remove additional production work.

## The eight additional live packages

| Package | Occupied mechanism |
|---|---|
| `grh-arithmetic-simplifications` | One inverse-different element and a cyclotomic divided difference give an exact frame correction; whole-block scaling and one linear form per edge construct Frobenius-null directions. |
| `grh-direct-period-groups` | Apply Laplace's method directly on actual period groups with explicit compact lifts, eliminating a universal position group and measure transfer. A scalar resolvent/Krylov construction supplies the stationary position. |
| `grh-two-precision-descent` | Top/killing-precision Selmer descent with fixed prime-to-ell torsion; Fourier sampling on compact semilocal quotients; one-peak kernel approximation after diagonal-torus invariance. |
| `grh_adaptive_far_cutoff` | Favorable remote cutoff for one signed remainder combination from fixed-rate Gamma concentration and local analyticity. |
| `grh_archimedean_simplification` | Full common-kernel projection plus Gaussian negative moments; balanced-set omitted-point area bound; dual-coordinate proof of floor Haar normalization. |
| `grh_lattice_count` | Finite annihilator/residue-row counting for corank lattices and consecutive ideal-zeta products. |
| `grh_simplifications` | Integral residual-Schur/determinant-discrepancy bounds, character-module duality, removal of scalar Frobenius requirements, and Abel summation near one. |
| `grh_stationary_position` | Combined-node quadrature gives the stationary flag, isometry and compressed weight; parity-selective integer interpolation shortens the odd-Selmer uniform integer witness. |

The root team read all eight main mathematical reports, including included
TeX sections. The closer canonical, bordered-Hua, common-kernel, stationary,
lattice and analytic overlaps were checked directly. The 32-package
mechanism inventory was reconstructed from Git trees, the initial direct
audit, current report catalogues and targeted primary reading. This is an
exclusion census, not an independent verification of every proof and
every supplementary checker in all 40 packages.

## An additional real-place candidate not selected

A further candidate under investigation sacrifices the sharp last-column
factor. Canonical duality alone gives

\[
a^{-1}\le\|y^{-1}z\|^2\le\rho^2,
\qquad d=a+\|w\|^2\ge a,
\]

so `d⁻¹≤ρ²` holds at **every** floor. Equivalently, within the retained
normalized proof, the ordinary column Cauchy–Schwarz estimate gives
`|L_zz|≤ρ`, and the rank-one positive determinant is at least one. Thus a
coarser all-floor bound follows without the special lower-floor equality
or the top-floor Bessel-length argument.

No such all-floor `ρ²` substitution, extra `ρ^(2k)` tradeoff, or global
absorption of that loss was found in the complete historical canonical
report, the trace/Hua report's implementation/audit sections and bordered
notes, or the new archimedean report. All these preserve the sharp
last-column factor. The centered-spanning proposal asks generally whether
weaker orbital input can suffice, but does not give this estimate or its
global propagation.

This was **conditional clearance**, not a completed recommendation. A new
contribution must prove that the extra factor fits the actual remaining-term
budget and removes enough current proof work to be worthwhile. It should
reuse the existing normalized Hua interface, avoiding the package overhead
which caused the earlier canonical proposal to be declined. The common-vector
lemma must remain if its separate caller `norm_det_subframeBlock` remains;
removing its use from the majorant alone does not make it dead code.

The current global scales make that extra factor expensive: the relevant
frame-box radius is a large power of the conductor-scale parameter. No
successful propagation through the remaining-term budget was established
here. This candidate is not part of the final recommendation.

## Current recommendation: finite-jet remote-cutoff localization

`finite_jet_nonduplication.md` gives the complete targeted comparison for
the current recommendation. It is an incremental simplification **inside**
the already proposed adaptive far-cutoff route. A fixed finite polynomial
jet of the Laplace transform and a polynomially widening interval replace
the moving-order Gamma/Cauchy selection apparatus. The positive binomial
finite-difference identity itself is explicitly credited to the historical
real-sample proposal; its new consumer and quantitative sufficient contract
are the contribution.

All 180 text inputs of the historical 32-folder snapshot were retrieved
(54 TeX, 70 Markdown and 56 text files). Together with the 63 new live
inputs, they cover all 40 named folders in the union. Searches were followed
by primary reading of the closest analytic reports, implementation plans,
reviews and future questions. No equivalent finite-jet signed selection
theorem on a polynomially widening remote-cutoff window was found.

## Evidence files

- `current_historical_exclusions.tsv`: all 46 recorded folders and mechanisms,
  including the final six-folder supplement.
- `proposal_history_decisions.json`: exact snapshot trees and available decisions.
- `live_text_manifest.json`: hashes of 63 new live text inputs read by the team.
- `historical32_text_manifest.json`: hashes of 180 historical text inputs.
- `finite_jet_nonduplication.md`: exact overlap boundary and primary-source
  comparisons for the final recommendation.
- `live_inputs/`: local research copies of those inputs; not a new deliverable
  and not necessary to redistribute in the user's report archive.
- Initial `proposal_audit.md` and `canonical_frame_candidate.md` carry
  explicit supersession/withdrawal notices and should not be cited as
  current novelty claims.
