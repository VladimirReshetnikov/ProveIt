# Novelty audit for the coherent-state Gaussian kernel proposal

## Scope and conclusion

Repository: `VladimirReshetnikov/ProveIt`. Current baseline: `9728890ff07679e97537b5c8ff90a9c948f867b7`.

**First freshness check:** remote revision `11c18117e4851f82a2d3c8475994d61c2491f96f` has 12 proposal directories, compared with 13 at the initial pin. Its proposal diff only removes `bessel_dual_completion`, whose mechanism remains excluded.

**Final freshness check:** remote revision `9e26daab18c61da7fd9c994d667c4195d574f2c2` has 10 proposal directories. Relative to the first check, it removes `grh-green-socle-simplifications`, `grh_green_character_simplification`, and `proof_simplifications`, and adds `grh_quadric_density`. All removed mechanisms remain excluded. The new README and complete `quadric_density.tex` were read directly; the conditional finite-place Haar-density argument is distinct from the coherent-state kernel, as detailed below. `PolynomialVectors.lean` and `OscillatorPair.lean` are unchanged from the initial pin through the final check. The local checkout remains at the initial pin. `freshness.json` preserves all three snapshots and their diffs; the CSV records presence at each.

**Bounded conclusion:** no proposal found in the inspected current texts or the relevant historical primary texts proposes an explicit general block coherent-state Gaussian kernel as the common source of the real Weil polynomial-action formula, its infinitesimal derivative, and the harmonic-action specialization. This is a nonduplication conclusion about the inspected repository collection, not a priority claim for the classical coherent-state/Bogoliubov mathematics.

The candidate must not count the Fock density/weighted-approximation simplification, compact diagonal eigenvector action by itself, Gaussian integration by itself, or finite Weyl Gram adjoints as new work. Those mechanisms are already present in the source or the proposal corpus.

The proposed new replacement has a distinct contract: calculate the real Weil transform on exponential generating vectors for an arbitrary `u=[A B; C D]`, then take coefficients to obtain the normal-ordered polynomial action. The remaining analytic work is to justify the generating-vector formula and differentiation under the integral with the source's exact conventions. This audit does not establish that analytic theorem or measure net Lean savings.

## Current corpus actually reviewed

The inventory covers all **13 directories present at the pinned current commit**, with **76 fetched primary TeX/Markdown texts and accompanying audit tables**. Primary reports and their mathematical proposal sections were read; the whole current text collection was also searched for coherent-state, Bogoliubov, Wick, normal-order, oscillator, raising/lowering, and Gaussian-kernel terms. The manifest is `proposal_manifest.json`; the broader mechanism inventory is `proposal_inventory.md`.

The final freshness pass adds direct full reading of the two primary texts in `grh_quadric_density`. The resulting exclusion union contains 50 distinct folders; removal from the current collection never removes an earlier idea from the exclusion list.

Existing historical audit tables were used to conservatively exclude the mechanisms of **46 recorded folders**. They are secondary reports of earlier proposals. They do not license claiming that all 46 historical primary reports were independently read in this session.

For the present candidate, four relevant historical primary texts were additionally fetched and read directly. Their exact revisions and scope are below. A fifth directly checked historical source, stationary-position arithmetic, pertains to an abandoned rank-parity candidate and is not needed to support the coherent-state conclusion.

## Nearest current proposal: grh-parahoric-fock

### Existing mechanism

`fock.tex`, section “Polynomial approximation in Fock space by a circle average,” lines 4–35 states the approximation problem and the new common sequence. Lines 37–75 define the signed circle rotation and Fejér kernel and extract finitely many polynomial coefficients from the reproducing kernel. Lines 77–108 prove weighted convergence and finite-rank contractivity.

Primary immutable source:
https://github.com/VladimirReshetnikov/ProveIt/blob/9728890ff07679e97537b5c8ff90a9c948f867b7/Analysis/GeneralizedRiemannHypothesis/docs/proposals/grh-parahoric-fock/fock.tex#L4-L108

The exact source boundaries are recorded in `fock.tex` lines 132–147: `WeightedNorms.lean` 226–398 and `PolynomialVectors.lean` 201–220. The nearby scalar Gaussian estimate has independent consumers and is retained.

https://github.com/VladimirReshetnikov/ProveIt/blob/9728890ff07679e97537b5c8ff90a9c948f867b7/Analysis/GeneralizedRiemannHypothesis/docs/proposals/grh-parahoric-fock/fock.tex#L132-L147

### Why the candidate is additional

The Fejér proposal averages the **signed scalar circle subgroup** in the existing reproducing model. Its output is an approximation theorem for arbitrary Fock vectors in weighted L1 norms. It does not compute the transform of a generating exponential under a general noncompact block unitary matrix, derive normal ordering, or derive the infinitesimal real Weil action from one kernel.

A possible source of confusion is explicit: `integration.tex` line 3 notes that density is used inside the real Weil derivative proof near the then-current line 460. That is a retained dependency. Replacing the derivative proof through a generating kernel may consume the simplified density theorem if needed, but cannot claim those density lines as a second saving.

https://github.com/VladimirReshetnikov/ProveIt/blob/9728890ff07679e97537b5c8ff90a9c948f867b7/Analysis/GeneralizedRiemannHypothesis/docs/proposals/grh-parahoric-fock/integration.tex#L1-L5

The proposal's own comparison at `integration.tex` line 12 distinguishes the earlier single-highest-weight peak construction and finite Weyl Fock pairings. Those historical neighbors were checked directly below.

## Other current near neighbors

| Proposal | Exact source locator | Occupied mechanism | Distinction |
|---|---|---|---|
| `bessel_dual_completion` | `text/gram_jet.tex`, lines 1–68, “A pointwise derivative bound for the Bessel Gram section” | A real first-jet product rule estimates an explicit finite-dimensional Gram-section map. | The derivative is of a geometric section in stationary Bessel coordinates; it is not the derivative of the real Weil representation or a generating-exponential transform. The candidate should not count the Gram-section derivative block. |
| `grh_direct_convolution_2026-11-28` | `report.tex`, sections 3–5, lines 154–309 | An autocorrelation identity, adjoint-Fubini, and original-quotient norm transfer remove an intermediate Hilbert representation. | This is a scalar Schur/convolution estimate. It does not compute oscillator coefficients or polynomial action. |
| `grh-trace-lattice-simplifications` | `cayley.tex`, section beginning line 1 | A bordered Hua–Pickrell recurrence evaluates compact Haar mass in Cayley coordinates. | This is a compact-group mass normalization, not a coherent-state action kernel. |
| `grh-characteristic-polynomial-filters` | `grh_simplification_report.tex`, sections 3–5, lines 266–603 | Characteristic cofactors isolate finite-dimensional eigensystems and transfer trace identities. | Its use of polynomials is finite spectral filtering, not polynomial vectors in an analytic oscillator representation. |

All of the other current reports concern arithmetic congruence, finite Green characters and source dimensions, prime-cutoff selection, twist selection, or determinant/colength assembly. The per-directory distinctions are in `exclusions.csv`.

## New proposal at the final freshness check: grh_quadric_density

**Direct texts:** `README.md` and the complete `quadric_density.tex`, read with `git show` at `9e26daab18c61da7fd9c994d667c4195d574f2c2`. Their Git blob identifiers and SHA-256 hashes are recorded in `freshness.json`.

https://github.com/VladimirReshetnikov/ProveIt/blob/9e26daab18c61da7fd9c994d667c4195d574f2c2/Analysis/GeneralizedRiemannHypothesis/docs/proposals/grh_quadric_density/quadric_density.tex

The target is the finite-place centered-box bound for the standard Hermitian quadric. Section 1, TeX lines 56–86 (printed page 2), states the fiber-density estimate. Section 2, lines 89–125 (page 3), changes integral coordinates to hyperbolic pairs and conditions on one half-vector. The remaining linear map pushes Haar probability to Haar probability on the content ideal; a surjective trace and measure domination bound its output. Section 3, lines 127–143 (page 4), averages the content-ideal index, scales the box, and uses continuity of the disintegration to obtain the estimate at every fiber. Section 4 gives an exact even-rank local density formula. Section 5, lines 179–191 (page 6), targets `StandardQuadrics.lean` and the `ResidueClasses`, `ClassGaussSums`, and `SemilocalDensityBounds` import closure.

**Distinction:** this is a nonarchimedean Haar-probability conditioning argument for a quadratic-form density. It supplies neither a real Fock generating-vector transform nor a normal-ordered polynomial action or oscillator derivative. The term “kernel” refers to the existing disintegration kernel along a finite-place quadratic map. Its linear conditional law and ideal-index average remain occupied territory and are excluded from the present proposal. The new package's claims of standalone verification and gross source savings were read, not independently reproduced in this audit.

## Historical primary reports directly checked

### 1. gram_adjoint_simplification

**Direct text:** `gram_adjoint.tex`, fetched at `eb9042632abb817da924f5cf64164ef02d7750b0`, the parent of its retirement commit `c6c4d4c932caafd40779cee0599804b8f7782a2c`.

https://github.com/VladimirReshetnikov/ProveIt/blob/eb9042632abb817da924f5cf64164ef02d7750b0/Analysis/GeneralizedRiemannHypothesis/docs/proposals/gram_adjoint_simplification/gram_adjoint.tex

Sections 2.1–2.3, source lines 47–121, prove a scaled integral adjoint by the finite-dimensional integer Weyl Fock pairing `GH=hI`. In particular lines 75–91 explain the matrix of polynomial differential pairings and the one-hook improvement. Section 3, lines 123–191, proves paired-conjugation dual-norm bounds. Section 5, lines 240–248, identifies the comparison-operator frame construction and discusses an optional discriminant-group exponent.

The report uses a polynomial differential pairing at zero. It does **not** give a real Weil coherent-state kernel, Bogoliubov transformation, or normal-ordered oscillator action. Its “Fock matrix” is a finite-dimensional Weyl Gram-dual matrix, and its consumer is gluing-adjoint integrality and size. This distinction survives the report's broad future question about reusing integral-adjoint interfaces elsewhere.

The retirement commit message was also checked: it records implementation of the integral-column argument and the paired-conjugation norm proof while retaining the original physical comparison operator normalization.

### 2. grh-two-precision-descent / single-peak.tex

**Direct text:** `single-peak.tex`, fetched at `8a46c237166c8473d6dfac37fe998cd14fe3ff5e`.

https://github.com/VladimirReshetnikov/ProveIt/blob/8a46c237166c8473d6dfac37fe998cd14fe3ff5e/Analysis/GeneralizedRiemannHypothesis/docs/proposals/grh-two-precision-descent/single-peak.tex

Section 1, lines 21–34 (printed page 1), uses the source's **existing compact diagonal Weil action** to show that the chosen minor-product polynomial is a torus eigenvector. It then proves conjugation invariance of a reference kernel. Section 2, lines 37–68 (page 2), projects one holomorphic approximant to its highest-weight component. Section 4, lines 86–103, targets theta-product separation and joint-integrability blocks.

This report uses a special compact-action eigenline to simplify one peak-isolation argument. It does not supply a general noncompact block kernel or regenerate the full polynomial/derivative action formulas. The compact diagonal specialization is occupied territory and should be presented only as a consistency check of the candidate.

### 3. grh_archimedean_simplification

**Direct text:** `report/report.tex`, fetched at `f05a07be3bda29ddd100931fdb4bb28aeeaaa52b`.

https://github.com/VladimirReshetnikov/ProveIt/blob/f05a07be3bda29ddd100931fdb4bb28aeeaaa52b/Analysis/GeneralizedRiemannHypothesis/docs/proposals/grh_archimedean_simplification/report/report.tex

Section 2, beginning line 141, proves a Gaussian negative-moment bound for an orthogonal projector. Lines 233–252 explicitly reuse the existing `New.Fock.integral_gauss` and account for its normalized measure. Section 3, lines 255–359, applies it to the common-kernel gauge. Sections 4–5, lines 361–516, use balanced sets for depth and dual columns for Haar measure. Section 6, lines 518–577, lists the local integration surfaces.

The common primitive is Gaussian integration; the occupied mathematical result is a negative-moment inequality for `||Pu||` and a geometric frame/gauge bound. The candidate instead evaluates a complex generating integral with linear sources and obtains an operator identity. Reusing the same existing Gaussian theorem is compatible; claiming Gaussian integration itself as the novelty would be inaccurate.

The report includes `verification.tex`; that ancillary build-record file was not needed or read for this mechanism comparison. The complete mathematical main report was read.

### 4. grh_simplification / sections_triangle.tex

**Direct relevant section:** `sections_triangle.tex`, fetched at `a4a5474ef487d8c8e0bcb317ca10bdb3161f9ef3`.

https://github.com/VladimirReshetnikov/ProveIt/blob/a4a5474ef487d8c8e0bcb317ca10bdb3161f9ef3/Analysis/GeneralizedRiemannHypothesis/docs/proposals/grh_simplification/sections_triangle.tex

Lines 4–68 retain a “mixed Gram” identity, meaning an arbitrary ambient first vector and a vector from the target subspace in the second slot, for the **same lift and twist**. Its novelty is a scalar-cost and determinant interface for the triangular chain; lines 71–180 carry crossing budgets and boundary cancellation.

It contains no oscillator generating kernel or polynomial action formula. Only this relevant section of the historical package was directly read here; its other mechanisms remain conservatively excluded through the historical summary.

## Historical items reviewed only through summaries

For the remaining historical folders, `exclusions.csv` explicitly says “historical secondary mechanism audit only” unless a direct text above was read. In particular the older canonical-frame, trace/Hua, orbital-exchange, finite-grid, Frobenius-prefix, Ribet, sparse-selector and centered-theta packages are not upgraded to direct primary review merely because a current report summarizes them.

Their recorded mechanisms remain excluded. None of the recorded mechanisms describes the candidate general coherent-state transform. This supports only the bounded conclusion at the top, and no stronger exhaustive historical priority assertion.

## Reproducibility and handoff

The CSV has one row per folder in the 46-folder historical/current union, plus any current folder missing from that historical table. Columns identify the folder, mechanism, distinction, review depth, baseline source and primary locators where directly available. Current-folder status is determined from the pinned manifest, not from the stale “present” flags in the older exclusion table.

There are **50 rows**: the 46 historical-table folders, the initially current `grh-parahoric-fock`, `grh_direct_convolution_2026-11-28`, and `grh_finite_jet` folders, and the newly added `grh_quadric_density`. The initial 49-folder union included 36 historical folders: five with relevant primary material directly read (four relevant to this candidate, plus the stationary-position arithmetic check), and 31 with secondary mechanism review only. The new quadric package has direct primary review. Presence columns distinguish the initial 13-directory snapshot, the first 12-directory freshness snapshot, and the final 10-directory snapshot.

Fetched relevant historical primary texts are retained under `research/historical/`. All source analysis was read-only. No proof source or external repository was changed.

