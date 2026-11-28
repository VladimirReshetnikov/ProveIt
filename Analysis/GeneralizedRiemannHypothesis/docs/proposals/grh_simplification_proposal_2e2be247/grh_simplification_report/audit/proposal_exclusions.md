# Proposal exclusion audit

Reference: `VladimirReshetnikov/ProveIt`, commit `2e2be247561b157e0c6fe9d2ac061a444865c54b` (2026-11-28). Directory: `Analysis/GeneralizedRiemannHypothesis/docs/proposals`.

The current directory contains **14 proposal bundles**. The downloaded prose corpus contains **57 `.tex`, `.md`, and main `README.txt` files**. There are also numerous old-proposal inventories in these bundles. Those historical references are useful exclusion signals; they must not be added to the count of current folders. Several previous proposals were implemented and retired, while one coefficient-contraction proposal was retired because a dependent transporter did not match the actual source.

The authoritative prose was inspected in the repository at the pinned commit. The accompanying manifest records its file identities. This is an exclusion audit, not an end-to-end Lean verification.

## Current bundles and mechanisms already occupied

| Bundle | Existing mathematical replacement and consumers | Scope that a new proposal must not simply repeat |
|---|---|---|
| `bessel_dual_completion` | Explicit duals for the stationary Bessel frame from lower interpolation coefficients, centered pairings, half-Gram correction. Constructs the conjugating matrix at the Bessel real place and proves `1 + norm x <= b^(4n)`. Independent Gram-section first-derivative bound. | Explicit completion of the stationary quadrature frame; balanced factorial estimates; compressed-power exactness through degree `2d+1` and the first defect; product-rule control of a Gram section. Source replacement regions are the generic Bessel length construction and its converse estimates, not the whole Bessel theory. |
| `grh-arithmetic-simplifications` | A cyclotomic divided difference and one inverse-different element give an exact identity correction to a tight-frame operator. A second construction realizes Frobenius-null frame directions by whole-block scalings and one linear form per edge incidence. | Single-seed integral frames, trace-one numerator, simultaneous local unit witness, fixed conductor coprimality, sign-side null frame choices. Targets `ShortVectors` and derivative jet-count callers, including `Sharpness/BoundAttained`. |
| `grh-characteristic-polynomial-filters` | Normalized characteristic-polynomial cofactors isolate generalized eigenspaces and give direct twisted eigensystem transfer without `End(V) × End(W)`. Reuses the filter for eigenfunctional-to-eigenvector and finite-word certificates; optional positive-Hermitian removal of a remaining strong generalized-space consumer. Independent Abel estimate for regular Dirichlet L-functions. | Polynomial spectral filtering, cyclic-trace enforcement of twists, finite intersection of twist constraints, direct word certificates. Direct bounded-discrepancy Mellin/Abel replacement of three-lines estimates is already present. |
| `grh-trace-lattice-simplifications` | Interpret the finite-index discriminant as a Euclidean trace-lattice covolume, identify complementary-section height, obtain Siegel equations from a box and successive minima, count subspaces by packing and orbit multiplicity. Independently evaluate compact unitary Haar mass directly in its Cayley chart. | Trace-lattice complementary-rank bounds; box packing; elementary successive-minima Siegel witness; tuple multiplicity; Cayley/Hua normalization. The existing rank helper has another consumer and remains. |
| `grh-two-precision-descent` | Selmer descent needs exceptional-slope avoidance only at top precision and the current module exponent. Residue-field requirement becomes `q > 2 r min(2,e) + 1`; a fixed prime-to-ell root of unity supplies q. | Top/current-precision descent and elimination of a precision-dependent coefficient-field requirement. Also two substantial companions: compact-quotient Poisson sampling for the spanning sieve, and one-peak theta-product separation by torus invariance of its reference kernel. |
| `grh_adaptive_far_cutoff` | Keep `R_Q(x1) − rho R_1(x1)` signed. Fix ranks, CM field, sparse places, and rho, then use positive fixed-rate Gamma averaging or a Gaussian alternative plus local Laplace holomorphy to choose a favorable logarithmic far cutoff. | Replacing quantitative pointwise far-tail PNT by signed averaged selection; changes in order of arithmetic parameter selection; integer-rounding control. Auxiliary-prime distribution estimates remain. |
| `grh_frobenius_prefix_review` | Work modulo final precision `p^(K+1)` throughout unramified lift-ideal Frobenius descent; recurrence `n -> floor((n+w+K)/p)`; pay factorial cost once. Finite-prefix and cyclic full-profile formulas, including mixed annihilators. | Final-modulus unpaid descent, profile/geometric summation, splitting initial/depth/Tate-dual budgets (explicit follow-up direction). General ramified descent cannot be deleted from this result. |
| `grh_lattice_count` | Count congruence rows by finite cokernels and exact full-rank class formulas. At the pre-averaging interface replace `2^k H^(2 rho+6)` by `H exp([E:Q])`, with quotient-size division in full rank. Consecutive zeta exponents streamline recursion. | Finite-index row restrictions, kernel/cokernel counting, full-rank congruence class identity, use of consecutive zeta factors. |
| `grh_simplifications` | Full matrix span makes the finite congruence-Hom module cyclic; determinant discrepancy annihilates it. Ordinary Frobenius replaces prescribed-cyclotomic scalar Galois witness, improves `n v_ell(G_D)` to `v_ell(G_D)`, and removes associated root-closure burden. Independent truncated Abel estimate gives `regularL <= 40 l`, derivative `<= 80 l^2`. | Integral Schur/intertwiner bound, socle check, ordinary-Frobenius determinant gap, field/root closure simplification. Scalar inertia remains needed. Abel/three-lines replacement is duplicative here and in characteristic-polynomial filters. |
| `grh_stationary_position` | One combined-grid top-coefficient identity constructs the entire stationary position, normalized cardinal columns, compressed weight, hyperbolic flag, and coordinate bounds. Independent odd-Selmer scalar witness via product of Bernoulli sums restricted to required parity. | Quadrature-based stationary point; one combined interpolation; parity-selected odd-Selmer integer exactly `2^phi(N)` smaller; integer interpolation and eigenvalue divisibility. |
| `proof_simplifications` | Two short Dirichlet polynomials and quadratic large sieve select a good auxiliary prime; elementary Fourier-completion variant. Direct smoothed Perron inversion at far cutoff. Stronger ramified-source rank recurrence. | Analytic selector, exceptional-prime power savings, smoothed Perron tail, `b^-4` near-spanning at fixed translate budget. |
| `rh-simplifications` | Direct two-moment ramified-source recurrence with asymptotically sharp constant 19; finite Lagrange interpolation on a sparse torsion grid gives uniform simultaneous specialization independent of number/degrees of test polynomials; quadratic large-sieve selector. | Roots-of-unity specialization, sparse shells, common character powers, rank recurrence, sieve endgame. Endpoint already spells out Landau via nonnegative Taylor moments. |
| `shorter-theta-lift-proof` | Short character sums, smooth Fourier blocks, area cost of a zero; quadratic-large-sieve shortcut; direct ramified spanning recurrence; separate uses of classical PNT for far cutoff and prime windows. | Poisson/large-sieve twist selection, direct centered trace recurrence, far-cutoff interpolation, elementary explanation of Landau positivity. |
| `signed_theta_gain_simplification` | Separate signed local loss of divisibility from colength cost; compare one fixed determinant by the signed product formula without global rounded rational normalization. Colength budget `150 f a log b` per source dimension; resulting `O(f a (log b)^4)` comparison. | Signed normalization-free determinant, rank-weighted colength, exterior-power refinements, paired-only twist uniformity, sharper lift heights. These future directions are explicitly discussed, not vacant proposal space. |

## Especially close potential duplicates

### Analytic endpoint

1. **Qualitative far-tail information:** already occupied by adaptive cutoff. Simply replacing pointwise PNT with an unspecified `o(1)` is invalid at the old scale; adaptive cutoff is the proposal that changes quantifier order to make a local analytic statement suffice.
2. **Direct Abel bounds:** twice occupied, with actual constants and source contracts.
3. **Pringsheim or positive Taylor coefficients:** already explained in the current endpoint papers and explicitly considered in the Frobenius-prefix report as too small a change to justify significant overall savings. A historical real-sample/nearest-pole proposal also changes Landau.
4. **Only avoiding a candidate zero:** existing selectors work on a fixed-height rectangle containing the candidate and the relevant real zeros. Weakening to finitely many points must also preserve the residue sign condition on the real axis; merely changing the target set is unlikely to be new unless it supplies a different proof and quantified deletion.
5. **Poisson on a compact quotient:** already the `quotient-sampling.tex` companion to two-precision descent, including the exact Haar/covolume normalization and direct semilocal caller. Do not present this as an untouched opportunity.
6. **A single reproducing peak:** already the `single-peak.tex` companion. It proves compact-conjugation invariance of the reference kernel by the eigenline of its Fock polynomial, then projects one approximant and recovers the existing numerical contradiction.

### Arithmetic and local algebra

1. **Roots of unity:** current interpolation package plus historical mixed-radius and Newton/common-shell variants. A resultant/norm repackaging needs a demonstrably different contract or substantial mathematical mechanism; generic avoidance of bad roots is already covered.
2. **Selmer rank/precision dependence:** top/current precision and fixed residue field are occupied. The current-exponent test handles unit coordinates; top precision controls growth. Both are explicitly justified as needed.
3. **Frobenius lift ideals:** prefix report includes nonconstant finite profiles and full cyclic profiles, not only constant weights. Its proposed budget separation is also already stated.
4. **Odd Selmer arithmetic integer:** parity product and integer interpolation already provided.
5. **Ribet lattice/first-order congruences:** several historical module-duality and dual-fitting proposals are recorded and may already be implemented. New work must compare the current source rather than an earlier giant proof region.
6. **Matrix eigenvalue extraction:** cofactor filters, ordinary eigenvectors, and positive-Hermitian finite-dimensional arguments already occupied.

## Historical proposal signals retained in the active reports

These are not present as current subdirectories, but the active reports contain enough descriptions to rule out recycling their central ideas. The principal complete historical inventory is `grh_simplifications/sections/proposal_inventory.tex`; additional scope is in `grh_frobenius_prefix_review/sections/proposal_exclusions.tex`.

| Historical bundle | Existing mechanism recorded in current corpus |
|---|---|
| `GRH_false_lift_averaging_proposal` | Finite-orbit averaging for false theta bottoms. |
| `centered_theta_lift_simplification` | Centered covariance, adaptive basis completion, independent random-product contractions, exterior-power budgets. |
| `cm_norm_theta_simplification` | Balanced local CM-norm cancellation and fewer theta copies while preserving integral valuations. |
| `cyclotomic-interpolation-and-theta-lifts` | Mixed-radius torsion shells, tensor interpolation, dimension-independent ceilings, bounded-power-series extensions. |
| `discrete_hecke_simplification` | Integral Pieri-cone/lattice counts, Smith-form descriptions, direct truncated colength and saturation of bad directions. |
| `edge_hecke_simplification` | Integral orbit traces, tensor symmetrization, threshold rank and exceptional elementary-divisor bounds. |
| `gram_adjoint_simplification` | Weyl-Fock Gram adjoints and calibrated branching normalization. |
| `grh-fourier-frames` | Integral Fourier frames, finite-place height counts and principal-minor ODEs. |
| `grh-inert-prime-polynomial-coefficient` | Finite polynomial coefficient for the inert-prime elliptic unit. |
| `grh_canonical_frame_proposal` | Canonical negative frames, bordered Hua integral. |
| `grh_coefficient_contraction` | Character transporters and coefficient contraction; later retired because its transporter equivalence did not match actual dependent representatives and compensating scalar. Do not revive without resolving that specific issue. |
| `grh_diagonal_sweep_proposal` | Deterministic nested sweep and diagonal-turn budgets. |
| `grh_dual_fitting` | Finite annihilator/relative Fitting bounds and matrix-unit row packing. |
| `grh_exchange_sweeps` | Deterministic exchange schedules and normalized Gram identities. |
| `grh_finite_grids` | Shallow-coordinate/deep-form finite-field grids, two-chart frequency-height counting, block-matrix minor ODEs. |
| `grh_frobenius_jet_simplification` | Finite theta-jet algebras, nilpotent Frobenius inversion, null moments and separate gradient witnesses. This differs from crystalline lift ideals but is still excluded. |
| `grh_integral_field_presentation_proposal` | One integral CM presentation; trace dual and different calculations. |
| `grh_order_tests_2026-11-27` | Norm and order tests replacing primitive labels, preserving common root-power consumer. |
| `grh_real_samples_and_nearest_poles` | Real finite differences and nearest poles replacing analytic Landau. |
| `grh_simplification` | Direct height certificates, determinant-first assembly, scalar homogeneity, exchange heights, power descent and branching. |
| `grh_trace_hua_simplification_2026-11-27` | Canonical Gram/Hua and finite spectral-trace recovery. |
| `newton_torsion_simplification` | Newton divided differences, common exact torsion order, cheap prefixes, minimal weighted coefficient and simultaneous powers. |
| `orbital_theta_exchange` | Canonical orbital sections, primitive-frame projection, twisted coinvariants and finite translation-difference certificates. |
| `projective_incidence_grh` | Point-hyperplane incidence/Cauchy-Schwarz for singular minors and corank tails. |
| `rh_sparse_theta_proof` | Reciprocal-variable hinge interpolation, sparse cutoff averages, Gaussian theta moments, prime subfamilies and fixed/shared blocks. |
| `ribet_lattice_simplification` | Elementary-divisor lattice duality and finite relation certificates. |
| `ribet_module_duality` | Evaluation-module duality and direct Cayley-Hamilton denominator bounds. |
| `theta-lift-simplifications` | Flag-compatible integral rows, denser order labels, paraboloid/digit sparse-place codes; summing individual denominators before maxima. |

## Rejected shortcuts with concrete reasons

- Full determinant bounds do not bound an almost-full minor: `diag(eps,...,eps,eps^(-(D-1)))` is the explicit obstruction. Missing-direction control is indispensable, and existing proposals already discuss exterior-power/completion work.
- Complex spanning does not improve the arithmetic index unless elementary divisors or residue-field ranks are controlled.
- Traces and Newton identities do not give exact integral-subalgebra membership with free denominators. This is a known obstacle to replacing the integral Amitsur layer.
- General ramified lift-ideal recurrence would require `(p-1)^2 - p e > 0`; at `e=p-1`, `w=1`, `a_i=K+1`, the recurrence holds but clearing fails. The prefix report includes this countermodel explicitly.
- Small-prime constant-sign conditions do not automatically solve the Tate-dual side: the third-side jumps are `-u-u'-1`.
- Replacing several depth preparations by one unproved aggregate budget loses a necessary multiplicity factor; `FewLowJumps` remains live.
- Enlarging the auxiliary modulus with chain length changes the `phi(Q)` cost and can destroy the fixed-modulus half-power argument.
- Coordinate sparsification of a gluing Gram operator does not preserve the actual false-lift orthogonality statement for glued period lifts.

## Follow-up audit: the selected Iwahori certificate and adjoint chain

The selected replacement concerns spherical Iwahori visibility, minuscule Satake, and the adjoint chain in `Lib/LocalGL/Iwahori`. Full-text searches of all current proposal prose find no discussion of `partialHecke`, `HeckeDegrees`, `SphericalChainLemma`, Bernstein operators, or a finite-Hecke symmetrizer. The characteristic-polynomial-filter bundle mentions `SortedExponents` when discussing eigenfunctional extraction; that generic extraction consumer remains distinct from the explicit polynomial symmetrizer identity.

To check the closest historical names directly, the actual four reports below were fetched at historical commit `692a43ef4e7941ecea85df9c591ce2532eea1b97`. The exact Git blob IDs and URLs are recorded in `historical_hecke_gram_audit.json`. Their full texts were searched and the mathematical replacement/implementation sections inspected.

| Historical report | Actual source consumer and replacement | Why the selected replacement is additional |
|---|---|---|
| `discrete_hecke_simplification/discrete_hecke.tex` | `PieriCone`, `DefectCount`, and `ElementaryDivisorTheorem`; integer cone counts and direct saturation of bad Smith directions. | Its Hecke operators act on the marked-prime arithmetic lattice/Schur side. It contains no Iwahori symmetrizer, spherical visibility, Satake, or parahoric adjoint-chain replacement. |
| `edge_hecke_simplification/report.tex` | `InvariantAverage`, `AveragingMap`, and exceptional elementary divisors; polynomial orbit traces and symmetric tensors. | Its averaging contract is an integral polynomial functional that kills weighted bad monomials. It does not identify maximal-compact averaging through finite simple Hecke generators. |
| `gram_adjoint_simplification/gram_adjoint.tex` | `LiftVolumeHeight` and the Weyl-Fock `weylGram_mul_fockPairing` identity; (GH=hI) proves integrality of a scaled gluing adjoint. | The new identity (X_1X_1^*y=(q^n/q^2)(y+(q^n-1)e_Ky)) is an identity in the finite local Hecke action on tail-parahoric fixed vectors. Its purpose is to remove the partial-Hecke hyperplane-count/dual-count interface. There are no Weyl coordinate lattices, hook denominators, or gluing integrality changes. |
| `projective_incidence_grh/report.tex` | `PositiveType` and `MomentBounds`; projective point-hyperplane incidence Gram matrices bound bad-minor mass and corank tails. | Finite projective counting is shared background, but its weighted positive-type second-moment contract is separate from the exact local Hecke adjoint recurrence. Its result does not provide the proposed operator identity or consume the targeted partial-Hecke API. |

No one of these four texts contains the strings Iwahori, Satake, Bernstein, spherical, `partialHecke`, `HeckeDegrees`, or `SphericalChain`. This is a repository nonduplication audit, not a priority claim for classical finite-Hecke theory or for abstract Gram identities.

The companion reuse is material: after direct spherical-vector Satake removes one partial-Hecke consumer, the finite-Hecke adjoint identity removes the second live consumer in `SphericalChainLemma`. Without that second step, claiming the entire partial-Hecke block was deletable would be incorrect. Source helpers with unrelated consumers, especially `parahoricEigenspace` and most of `SortedExponents`, remain.
