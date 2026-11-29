# Current proposal exclusion audit

Repository: VladimirReshetnikov/ProveIt

Pinned revision: `42fef19fc350f962f2764d4f969997453437fe61`

Path: `Analysis/GeneralizedRiemannHypothesis/docs/proposals`

## Main finding

All twelve current collections were inspected at primary-text level for recommendations, mathematical mechanisms, source interfaces and overlaps. Shorter compressed mathematical reports were read more extensively; long reports were read in targeted sections. This is a novelty/exclusion review, **not an independent verification of every proof in every report**. Existing component-check claims below are attributed to those reports; this audit did not replay them.

The current directory count understates prior work: retained packages contain cumulative inventories of 50--56 earlier named packages, many subsequently retired after implementations. The historical same-name `grh_simplification` is different from the current package. Conservative exclusions below retain mechanisms from those historical summaries without claiming to have independently read all historical primary papers.

User instruction means savings must be incremental relative to earlier proposals. Counting an entire old source file targeted by a previous proposal is invalid. Claims below about line budgets belong to each report's own older pin, not automatically to the current source.

## Twelve current collections

### 1. grh-tuple-packing-and-minors

[Immutable package](https://github.com/VladimirReshetnikov/ProveIt/tree/42fef19fc350f962f2764d4f969997453437fe61/Analysis/GeneralizedRiemannHypothesis/docs/proposals/grh-tuple-packing-and-minors); primary text: `report.tex`.

**Occupied mechanism.** Finite tuples partition by the exact submodule they generate. Uniform generation probability over finite local quotients bounds lattice-index zeta sums, simultaneously for arbitrary rank, rank-one mass, and selected places. Squared modulus equalizes generation probabilities. Independent ordered matrix-word two-crossing estimate replaces the block-flow principal-minor argument.

**Target interfaces.** Lib/SiegelWeil/Mass.lean; New/Spanning/RemainingTerms/Discriminants.lean; Lib/Adelic/Adeles/SemilocalProducts.lean; New/Spanning/MainTerm/FillingLevel.lean; New/Appendix/DiscreteSeries/MinorSecondOrder.lean

**Reported footprint/status.** 184 physical arithmetic lines plus 230 private minor lines at its source pin; gross only.

**Novelty boundary.** Do not propose finite-quotient/Nakayama generation as a new lattice-zeta proof, or the two-crossing trace-norm word estimate as a new minor bound. Its ODE predecessors also remain prior work.

### 2. grh-two-simplifications

[Immutable package](https://github.com/VladimirReshetnikov/ProveIt/tree/42fef19fc350f962f2764d4f969997453437fe61/Analysis/GeneralizedRiemannHypothesis/docs/proposals/grh-two-simplifications); primary text: `report.tex; genus.tex`.

**Occupied mechanism.** Additive Fourier transform of the conjugacy-averaged finite Bessel character becomes a normalized independent-Krylov-list count. Compatible-basis fibres supply the second moment and a sharper trace bound. Separately encode inverse frames in a discriminant group at fixed Hermitian Gram matrix to distinguish definite unitary double cosets.

**Target interfaces.** New/Spanning/Unfolding/Moments.lean; New/UpperBound/Size/ClassCount.lean

**Reported footprint/status.** 232 physical lines of finite-mass derivation; class-count replacement spans cited estimates/construction, not the whole short-basis library.

**Novelty boundary.** Krylov here is finite matrix-algebra Fourier, not the historically proposed real stationary-frame resolvent. Genus residues must be credited even if reformulated as discriminant-group gluing.

### 3. grh_adaptive_far_cutoff

[Immutable package](https://github.com/VladimirReshetnikov/ProveIt/tree/42fef19fc350f962f2764d4f969997453437fe61/Analysis/GeneralizedRiemannHypothesis/docs/proposals/grh_adaptive_far_cutoff); primary text: `report.tex`.

**Occupied mechanism.** Freeze ranks, CM field and sparse places (hence the signed coefficient) before choosing a remote cutoff. Positive fixed-rate Gamma averages and local Laplace analyticity/Cauchy derivatives select a good signed remainder in [V,2V]. Separate Gaussian proof included.

**Target interfaces.** New/Reduction/OneSidedBound.lean; New/Reduction/Data/Sizes.lean and related constructor; analytic prime-remainder transform/quantitative PNT branch

**Reported footprint/status.** The prior direct-Perron/Tauberian deletion is expressly not new savings; selectors and constructor adapters are unported.

**Novelty boundary.** Any favorable signed cutoff, order-of-choices change, or local-holomorphy replacement for pointwise quantitative PNT substantially overlaps. Quantitative auxiliary prime windows remain necessary.

### 4. grh_adelic_minima_and_cm_periods

[Immutable package](https://github.com/VladimirReshetnikov/ProveIt/tree/42fef19fc350f962f2764d4f969997453437fe61/Analysis/GeneralizedRiemannHypothesis/docs/proposals/grh_adelic_minima_and_cm_periods); primary text: `report.tex; mellin.tex; evidence.tex`.

**Occupied mechanism.** Count every translated lattice ball by dyadic residues along the successive-minimum flag. Round-ball volume and factorial bounds prove a stronger adelic second-minimum inequality; a common dyadic phase is an alternative using existing polydiscs. Independently Gaussian Mellin/Poisson summation computes the regularized CM lattice-zeta endpoint and normalized Kronecker derivative.

**Target interfaces.** Lib/Adelic/Reduction/Minkowski.lean (target name confirmed in source macros); Lib/CM/KroneckerLimit.lean (target name confirmed in source macros)

**Reported footprint/status.** Minima: 205 physical/162 code lines at its pin. CM shifted-cell/variation work: 170 physical/138 code lines.

**Novelty boundary.** Residue counting of flags, round-ball second-minimum proof, common-phase ceiling averaging, and Gaussian Kronecker first-limit derivation are all occupied. Preserve exact CM derivative, area and discriminant calibration.

### 5. grh_cup_transgression_review

[Immutable package](https://github.com/VladimirReshetnikov/ProveIt/tree/42fef19fc350f962f2764d4f969997453437fe61/Analysis/GeneralizedRiemannHypothesis/docs/proposals/grh_cup_transgression_review); primary text: `grh_cup_transgression/report.tex`.

**Occupied mechanism.** Pass to additive quotient by smallPart. One equivariant cup homotopy H(u,v), safe-edge potentials, finite-path sum, and Frobenius-difference solvability descend a primitive of the cup. Abstract Lean components checked.

**Target interfaces.** New/Congruences/Lifting/CupProductBound.lean; selected SafeMoves.lean adapters

**Reported footprint/status.** Three core declarations total 152 physical lines; finite-path constructors another 113 affected lines, mostly retained arithmetic. No significant net reduction established.

**Novelty boundary.** Do not rebrand quotient-valued cup homotopy or Frobenius correction as new. Endpoint safety alone is insufficient: report gives generic countermodels even for bounded-torsion target. The hard safe-path arithmetic survives.

### 6. grh_finite_jet

[Immutable package](https://github.com/VladimirReshetnikov/ProveIt/tree/42fef19fc350f962f2764d4f969997453437fe61/Analysis/GeneralizedRiemannHypothesis/docs/proposals/grh_finite_jet); primary text: `report.tex`.

**Occupied mechanism.** On top of adaptive selection, widen log-cutoff window to [A,A^2] and use fixed-order positive binomial/exponential density N t exp(-tv)(1-exp(-tv))^(N-1). Its average is a finite difference of real Laplace samples; a fixed Taylor jet cancels low degrees and elementary tails select a cutoff with sufficient x^-2 error uniformly in c<=A^6.

**Target interfaces.** Adaptive cutoff selector and arithmetic scales; real Laplace prime-remainder interface

**Reported footprint/status.** Removes growing-order Gamma/Cauchy obligations in the proposed selector, not a second deletion of the original Tauberian file.

**Novelty boundary.** Finite-difference positive kernels were already historical; any fixed-jet real-sample remote selection in a wider window is occupied. No new pointwise Tauberian theorem follows.

### 7. grh_flag_density_simplification

[Immutable package](https://github.com/VladimirReshetnikov/ProveIt/tree/42fef19fc350f962f2764d4f969997453437fe61/Analysis/GeneralizedRiemannHypothesis/docs/proposals/grh_flag_density_simplification); primary text: `grh_haar_factorization/report.tex`.

**Occupied mechanism.** A quotient determinant on matrices modulo upper triangular real-diagonal algebra replaces signature-specific Jacobians. Complementary Haar factorization and one normalized triangular cutoff prove open-orbit integral identities. Unique positive QR restricts to compact Levi factors.

**Target interfaces.** Lib/DiscreteSeries/FlenstedJensen/FlagDensities.lean

**Reported footprint/status.** 452 disjoint gross physical lines: 142 quotient determinant, 102 general-point Jacobian/integration, 153 sign blocks, 55 final compact proof.

**Novelty boundary.** The source already mentioned compact Iwasawa/Haar; the occupied proposal supplies both signature cases, fixed-QR Levi decomposition and exact Haar normalization. Do not count a generic Haar-disintegration wrapper as new.

### 8. grh_rows_and_couplings

[Immutable package](https://github.com/VladimirReshetnikov/ProveIt/tree/42fef19fc350f962f2764d4f969997453437fe61/Analysis/GeneralizedRiemannHypothesis/docs/proposals/grh_rows_and_couplings); primary text: `report.tex`.

**Occupied mechanism.** Exact primitive-row moment E_a |a(C)|^-k=1/|C|. At fixed rational span sum killed lattices inside the row kernel to retain a convergent zeta argument at positive corank; dyadic vector-shell witnesses give polylogarithmic cutoffs. Independently a product-rule recurrence and Hasse derivatives extract an inert-prime coefficient witness directly from one raw series and its integral product, avoiding mixed jets in twice the variables.

**Target interfaces.** New/Spanning/RemainingTerms/LatticesOfCorank.lean; New/Spanning/RemainingTerms/Count.lean; New/Derivatives/Sharpness/Couplings.lean

**Reported footprint/status.** 327 arithmetic physical lines include earlier/shared work; Couplings 201 private physical lines and replacement of 506-564 theorem proof at its pin.

**Novelty boundary.** Both primitive-row averaging/sum-order reversal and direct Hasse coefficient extraction are occupied. The latter is separate from historical Frobenius-jet normal-form simplification and elliptic translated-x coefficient result, which are occupied too.

### 9. grh_simplification

[Immutable package](https://github.com/VladimirReshetnikov/ProveIt/tree/42fef19fc350f962f2764d4f969997453437fe61/Analysis/GeneralizedRiemannHypothesis/docs/proposals/grh_simplification); primary text: `grh_simplification.tex`.

**Occupied mechanism.** Define neighbour lattice directly by congruences, use an integral isometric section C=i+kc, and identify the selfdual-lattice vacuum by compact averaging. This eliminates the auxiliary square-unitary constructor rather than merely simplifying its use. Separately multiply by Weyl denominator and reconstruct orbital Laurent polynomial via torus Fourier coefficients, integrality and Bessel finite support.

**Target interfaces.** New/UpperBound/Seesaw/NeighbourLattice.lean; New/UpperBound/Seesaw/AdmissibleEvaluation.lean; Lib/DiscreteSeries/Character/MultiplicityOrbitalIntegral.lean

**Reported footprint/status.** 885 gross physical/604 code lines in neighbour review; 295 physical constructor lines marked removal. Fourier branch 355 gross physical lines. All net estimates unmeasured.

**Novelty boundary.** Earlier finite Weil columns and supplied-unitary witness shortcut expressly excluded. Historical same folder name grh_simplification described a DIFFERENT height/triangle/Gram mechanism, also prior work; name collision must not hide it.

### 10. grh_simplification_proposal_2e2be247

[Immutable package](https://github.com/VladimirReshetnikov/ProveIt/tree/42fef19fc350f962f2764d4f969997453437fe61/Analysis/GeneralizedRiemannHypothesis/docs/proposals/grh_simplification_proposal_2e2be247); primary text: `grh_simplification_report/report.tex; sections/*.tex`.

**Occupied mechanism.** One normalized finite-Hecke interface: denominator-free parabolic symmetrizer recurrence proves spherical visibility, direct compact average gives spherical eigenform via minuscule Satake, and tail-parahoric UU* identity yields root-chain recurrences. Separate exact integral residue projector D=P+pi(1-P), B=pi P+(1-P), followed by square-zero gauge, supplies local gluing.

**Target interfaces.** SphericalExponents.lean; HeckeDegrees.lean; SphericalChainLemma.lean; IwahoriCompatibility.lean; local gluing client

**Reported footprint/status.** 1027 gross Hecke lines and 289 disjoint gluing lines. Shared/root-chain/ramified APIs retained.

**Novelty boundary.** Finite Hecke recurrence is distinct from general spectral filters and earlier Pieri/Smith elementary-divisor proposals, but all are occupied. Do not delete ramified SortedExponents or above-coefficient-prime compatibility. Same residue kernel does not identify primitive Fourier labels.

### 11. shorter-theta-lift-proof

[Immutable package](https://github.com/VladimirReshetnikov/ProveIt/tree/42fef19fc350f962f2764d4f969997453437fe61/Analysis/GeneralizedRiemannHypothesis/docs/proposals/shorter-theta-lift-proof); primary text: `shorter_theta_proof.tex`.

**Occupied mechanism.** Quadratic twist selection by short Jacobi-character correlations plus Poisson completion and zero-area cost; alternative quadratic-large-sieve proof. Direct ramified-source spanning recurrence. Classical PNT far-cutoff and elementary real-argument interpolation.

**Target interfaces.** Lib/Analytic/QuadraticTwist; New/Reduction/Zeros/Criterion.lean; New/Spanning/SecondMoment and Reduction/ShortAndEnough interfaces

**Reported footprint/status.** Paper replacements, no compiled integration/net count.

**Novelty boundary.** Do not present large sieve/Poisson zero-density selection, affine missing-dimension recurrence, direct ramified source, or classical far PNT as new. Existing strengthened source rank contract may now be tighter than this older paper.

### 12. signed_theta_gain_simplification

[Immutable package](https://github.com/VladimirReshetnikov/ProveIt/tree/42fef19fc350f962f2764d4f969997453437fe61/Analysis/GeneralizedRiemannHypothesis/docs/proposals/signed_theta_gain_simplification); primary text: `signed_theta_gain.tex; FORMALIZATION.md`.

**Occupied mechanism.** Separate signed local divisibility gains from colength costs and apply product formula to one fixed determinant. Avoid rounded global rational normalization; extract stronger local colength before it is weakened. Preserves main lower-height and spanning/completion inputs.

**Target interfaces.** New/Reduction/MainInequality.lean and lattice/height normalization; New/UpperBound local colength/divisibility assembly

**Reported footprint/status.** Local budget <=150 f a log b per source dimension; schematic mR <=(1+O(1/log b))fa(log b)^4. No measured port.

**Novelty boundary.** Future directions explicitly include rank-weighted colength/exterior powers, paired-only twist integrality and refined lower-height loss; these cannot be sold as unexplored new ideas.

## Additional historical exclusions (secondary evidence)

The following mechanisms were read in the current package `grh_simplification/audit/novelty_summary.tsv`, supplemented by `grh_finite_jet/artifacts/proposal_exclusions.tsv`, current comparison sections and latest source inventories. They are exclusions, not new proposals. The text is a working inventory of existing descriptions. Prior inventories sometimes quote primary-paper review depths; that is not this audit's independent primary reading.

- **bessel_dual_completion**: Coefficient tails in Lagrange interpolation give explicit dual stationary Bessel vectors, a half-Gram isotropic correction and bounded conjugator; real product-rule bounds replace complex Schwarz estimates for the Gram section; compressed-power defect identity. No remote-cutoff selection.
- **centered_theta_lift_simplification**: Center Hilbert-Schmidt orbit covariance, work directly on the ramified source, improve missing-dimension recurrence and translate cost, adapt completion to actual rank deficit. A nonadaptive product-of-contractions proof is also included. Future questions cover unified rank-height optimization, weaker orbital moment input, rank-weighted colength, and direct exterior-power height avoiding completion.
- **cm_norm_theta_simplification**: Replace rational-square cancellation by CM norm-balanced theta products. Two local cancellation factors at unramified primes and three at the ramified prime yield a uniform four-copy sharpness theorem instead of twelve copies, with compatibility padding. Retains the deep theta/formal-group estimates.
- **cyclotomic-interpolation-and-theta-lifts**: Mixed-radius tensor interpolation gives torsion selection uniform in dimension and degree, including simultaneous powers of one character and bounded power-series variant. Also direct ramified-source near-spanning. This is superseded quantitatively by the common-shell Newton proposal.
- **Dirichlet_GRH_Weil_simplifications**: Finite Bessel equality gives the exact finite Weil vacuum column from orthogonal lattice translates, its support/cocycle formula and semilinear Galois transport. A fixed-line/coordinate-functional argument uses the supplied neighbour latticeUnitary and integral B0 = i g + k c to bypass the arbitrary-splitting unitary witness detour. Separately, differentiated Heisenberg commutation and ladder bounds give polynomial tail decay with norm exponent 2q, replacing the older rank-dependent exponent. The proposal retains the actual neighbourUnitary/latticeUnitary constructors and does not replace them by a directly specified selfdual lattice and a section C = i + k c.
- **discrete_hecke_simplification**: Replace real Pieri-cone volume and Riemann sums by signed integer-lattice counts, permutation-cycle determinants, and monomial-orbit cancellation. Saturate bad Smith directions directly. Future directions include finite coefficient/Ehrhart replacement of power-packing, actual Smith-factor propagation, and multiblock variants.
- **edge_hecke_simplification**: Integral orbit trace plus scaled symmetric tensors replaces Schur-algebra invariant averaging and its adjointness calculation; threshold Smith decomposition/low-rank perturbation replaces supplementary generators and Nakayama bookkeeping. Future directions explicitly ask to eliminate the average via a perfect pairing and to avoid power-packing in the defect bound.
- **gram_adjoint_simplification**: Existing integral Weyl-Fock Gram identity `G H = h I` supplies an integral scaled gluing adjoint; paired-conjugation norms remove auxiliary frame counting. Optional comparison operator scalar becomes `n_aut h` rather than `n_aut h^2`. Discriminant-group exponent improvement is also mentioned.
- **grh-arithmetic-simplifications**: One inverse-different element plus cyclotomic divided difference gives an exact +I frame correction with conductor-unit scalar; whole-block scaling and one linear form per edge construct Frobenius-null directions.
- **grh-characteristic-polynomial-filters**: Normalized characteristic-polynomial cofactors acting directly on the original vector spaces replace joint generalized-eigenvector constructions in auxiliary operator-pair algebras. Applications: twisted eigensystem transfer, eigenfunctional-to-eigenvector, finite-word certificates, optionally the unitary spanning consumer. Independent Abel truncation replaces a three-lines growth proof.
- **grh-direct-period-groups**: Apply Laplace period theorem directly on actual restriction/Bessel groups with explicit compact lifts; remove universal position group, surjectivity and measure transfer. Independent rational resolvent/Krylov chain constructs stationary position and all size bounds.
- **grh-fourier-frames**: Corrected finite Fourier blocks construct a short integral theta frame with bound coprime to the cyclotomic modulus; each block length detects only one prime. Companion results give archimedean height counting via two charts at every complex place and a block-column ODE bound for the discrete-series principal minor.
- **grh-green-socle-simplifications**: Weighted Mobius polynomial on primary socles gives Green values and degrees. Free level-map fibres give exact ramified dimension and short bases. Weierstrass cubic norm replaces two interpolations by a root count for integrality. No prime-remainder localization.
- **grh-inert-prime-polynomial-coefficient**: Prove the inert-prime unit coefficient of translated elliptic x by one finite residue-field polynomial substitution `t = z u^((p+1)/2)`, differential coefficient invariance, and a recurrence for coefficients of `(1+A X+X^2)^((p-1)/2)`. Replaces second derivative/ultrametric two-step induction; no inverse series or square root is needed.
- **grh-parahoric-fock**: Finite GL line/hyperplane stabilizer averages and a single projective return probability give E_P E_H = q^(-n) id + (1-q^(-n)) E_G on P-fixed vectors, hence the exact local T+ T- relation and adjointness. Signed-circle Fejer averages give one finite-degree contraction sequence converging in every finite weighted L1 moment, plus unweighted Fock density. Uses the existing Heisenberg reproducing identity, without replacing the Heisenberg construction.
- **grh-trace-lattice-simplifications**: Euclidean trace-lattice covolume and box packing prove Siegel witnesses and stronger complementary-rank subspace counts, compatible with an older finite residue-row lattice count. Separately compute compact unitary Haar mass in its Cayley chart using one integral/recurrence.
- **grh-two-precision-descent**: Two-precision descent tests an active Selmer row only at top precision e and its least killing exponent a; excludes 0 union Za union Ze and terminates by lexicographic length/exponent. A fixed prime-to-ell root of unity replaces residue-versus-ramification growth. Quotient sampling reconstructs continuous positive pushforward densities from absolutely convergent Fourier coefficients on compact semilocal quotients, removing full-adele test extensions. One-peak diagonal-torus conjugation invariance supplies one holomorphic approximant instead of a circle family.
- **grh-two-simplifications**: Additive Fourier transform of conjugacy-averaged Bessel character equals normalized count of vectors with an independent Krylov list; calculate compatible-basis multiplicities. Paired-place character has hook shape, so finite additive Plancherel supplies improved finite residue-group moment bounds. Separately inverse-frame residue codes inject fixed-Gram definite unitary genus classes, removing bounded adelic approximation.
- **grh_adaptive_far_cutoff**: Freeze arithmetic ranks/number field/sparse places first, then select one favorable signed remote cutoff in [U,2U]. Fixed-rate Gamma average, local Laplace analyticity, Cauchy derivatives, exponential tails and rounding replace pointwise quantitative PNT control. Independent Gaussian proof included.
- **grh_archimedean_simplification**: Full common-kernel projector plus Gaussian negative moments replaces selected orthonormal subframe and sphere-density estimate; balanced-set omitted-point area replaces exact realDepth; dual-column coordinates identify floor Haar measure directly.
- **grh_canonical_frame_proposal**: Keep the unnormalized negative dual frame in `OneRealPlace`, its positive Gram matrix, and use a bordered Hua determinant integral. Two geometric certificates recover the exact current public constant. Removes specialized triangular orthonormalization.
- **grh_coefficient_contraction**: Compute the entire anchored two-modulus first-column gauge stabilizer. Its order is twist-independent; normalize the weighted transporter sum to root-or-zero values, yielding initial coefficient budget one and exact period-scalar cancellation. Secondary proposal replaces multiset-of-roots certificates by integrality plus conjugate bounds, retains size bounds only at the trivial twist, and flattens the terminal joint class contraction. Explicitly treats canonical/diagonal sweeps, endpoint counts, redundant initial coset, and active-frontier representation as already proposed.
- **grh_coherent_kernel_proposal**: Evaluate real Weil action once on exponential generating vectors. Extract polynomial action, infinitesimal action and harmonic matrix coefficients from one Gaussian block kernel. First Lean port retains norm-level differentiability and identifies derivative using continuous point evaluation.
- **grh_compact_localization**: Coprime-primary spectral projector controls the primary plane. On its exact fibre, cuspidal right translation is conjugation by a polynomial Sylvester lift; compact support bounds the lift inside one compact upper-unipotent subgroup. Average there, thicken the vanishing fibre to a normalized compact-open orbit tube, and sum finitely many translates with constant multiplicity to annihilate every invariant distribution. Replaces noncompact block-diagonal slice/Iwasawa/Levi-Haar cancellation in CoprimeFactors and FibreIntegral; includes optional congruence graph cells.
- **grh_diagonal_sweep_proposal**: Deterministic minimum-coordinate strips replace arbitrary path search and strong induction. Charge only diagonal exchanges, obtain exact column product, and count initial and terminal endpoints at their actual ranks. Further questions include typed words, Fourier/support bounds, removing unused reflected initial coset, and using the savings to simplify parameter towers.
- **grh_direct_convolution_2026-11-28**: Retain scalar minimal-idempotent correlation identity. Derive sharp scalar Schur/convolution bound by adjoint-Fubini and Cauchy-Schwarz; transfer exact norm identity to original quotient. Remove orbit-family, double span induction, closure and Lp embedding. Exact formal-degree constant is preserved; this is not a new computation of formal degrees.
- **grh_dual_fitting**: Finite-length annihilator duality yields exact relative Fitting cost in one step. Specialize the actual relation lattice at zero and lift one determinant. Row-lattice/Morita packing gives exact block determinant with divisible coefficients. Future directions include one unified finite-torsion annihilator interface and reducing coordinate/gluing machinery.
- **grh_exchange_sweeps**: Canonical grid sweep with diagonal-only Fourier cost and exact column counts. Separately rescale triangle pairings and descent maps to make local commutation/adjoint laws unweighted, then telescope one scalar. Active-frontier path data and a categorical paired-diagram formulation are explicit future directions.
- **GRH_false_lift_averaging_proposal**: Replace bottom-of-tower shrinking cosets/local-constancy limits by one finite vector-valued Reynolds average. Stabilizers annihilate the bad locus; good compact support decomposes into finitely many block-datum orbits. Future directions explicitly include a generic equivariant compact-support theorem, direct cuspidality in quotient representations, and higher hyperbolic-plane support annihilation.
- **grh_finite_grids**: Choose shallow coordinates, extract the first surviving coefficient, and turn finite Hecke translation orbits into Cartesian grids by Frobenius/Vandermonde changes of coordinates. Root counting with multiplicity gives exact weighted depth bound. Companions count height-bounded Fourier frequencies using two charts at one finite place and replace principal-minor expansion by a block matrix flow.
- **grh_finite_jet**: Assume adaptive-cutoff architecture, widen cutoff log-window to [A,A^2], use fixed-order positive binomial/exponential density p_(N,t)(v)=N t exp(-t v)(1-exp(-t v))^(N-1). A finite difference of real Laplace samples and fixed Taylor jet cancels low degrees. Elementary tail control selects favorable signed cutoff, replacing growing-order Gamma/Cauchy obligations.
- **grh_flag_density_simplification**: Replace signature-specific coordinate Jacobians by determinant on quotient of complex matrices by upper triangular real-diagonal algebra. Use complementary Haar factors, a normalized triangular cutoff, and unique positive QR to derive both indefinite open-orbit integration and compact-Levi complexified invariance. Exact Haar normalization retained.
- **grh_frobenius_jet_simplification**: Keep the raw integral exponent in the theta-product factorization. Replace its complete double-indexed coupling normal form by finite null-moment divisibility and a first-gradient unit-coefficient signature for inert sharpness. This is distinct from the translated elliptic coefficient theorem, now separately occupied by the inert-polynomial proposal.
- **grh_frobenius_prefix_review**: Unramified Frobenius descent at fixed final precision with finite/nonconstant jump profiles, clearing coordinates once at the end, gives improved mixed-annihilator budget. Its finite prefixes and thin windows are arithmetic, not finite Taylor jets of prime-remainder transforms.
- **grh_green_character_simplification**: Stable-subspace counts give Green degree and character identities. Free-orbit coordinates give exact ramified dimension and shorter generators. A Bessel commutator proves Haar conjugation invariance. No remote-cutoff selector.
- **grh_integral_field_presentation_proposal**: A common two-generator integral presentation of the cyclotomic-quadratic field, coprime discriminants, and monogenic trace dual simplify ring generation/different. One reciprocal-polynomial derivative gives the phase. A Frobenius-orbit model centralizes prime decomposition/self-conjugacy, with separate nilpotent-sensitive ring congruences.
- **grh_lattice_count**: Finite residue-row annihilator counting replaces global corank lattice classification. Exact kernel index and geometric series yield consecutive ideal-zeta products; a separate full-rank class uses the annihilator ideal index. Targets LatticesOfCorank around276–658 while preserving the zeta endpoint.
- **grh_order_tests_2026-11-27**: Replace primitive finite-field labels by norm power tests plus one subgroup exclusion, retaining the common-root-power interface. Exact cyclic count and shorter union bound improve witness mass and bad-type loss. Several removed/older label bundles are also conservatively excluded.
- **grh_quadric_density**: Condition Hermitian norm on half the coordinates after hyperbolic pairing. Conditional Haar law lives on their content ideal; mean content index gives ideal-zeta density bound. Scalar modulus and continuous disintegration extend to every fiber; optional exact even-rank densities. Reuse existing content theorem or prove bilinear law directly.
- **grh_real_samples_and_nearest_poles**: Replace `IsPolar.landau` by finite differences from real samples, nonnegative Taylor coefficients, radial majorization, and a nearest-pole obstruction. Real-only transform and localized twist-selection contract. Future directions explicitly include fixed-point mollifier/real-axis selection and positive weighted averages avoiding bad real residues collectively.
- **grh_simplification**: Exact positive-power homogeneity of the actual consumer height and an additive scalar-cost calculus. One-vector Schur/commutant calibration replaces branching decompositions. Exact mixed-Gram recurrence and arbitrary matrix-chain crossing budget; determinants need no operator commutativity. Distinguish these mechanisms from generic triangle telescoping and Gram-adjoint proposals.
- **grh_simplification_proposal_2e2be247**: Explicit finite-Hecke identity (product over i<j of (X_i-a_j))(sum T_w)v=(product over i<j of (q a_i-a_j))v, proved by parabolic recurrence, gives spherical nonvanishing/eigenvalues without distinct roots. Companion UU* tail-parahoric Gram identity replaces partial-hyperplane dual-lattice root chains. Independent local gluing uses D=P+pi(1-P), B=pi P+(1-P), graph matrix and square-zero congruence gauge.
- **grh_simplifications**: Full matrix span makes integral DVR intertwiner module cyclic. Determinant discrepancy at ordinary Frobenius bounds its length, removing special scalar-cyclotomic Frobenius witness/common-root-power field; inertial scalar remains. Socle character supplies rank-one finite character dual adapter. Independent finite Abel growth proof removes remaining three-lines interpolation.
- **grh_stationary_position**: One combined-node polynomial quadrature identity constructs stationary flag/isometry/compressed weight with rank-one correction; remove wrong-parity eigenvalues from uniform odd-Selmer integer via integer polynomial interpolation.
- **grh_trace_hua_simplification_2026-11-27**: Bordered Hua/canonical unnormalized dual frame overlaps the separate canonical-frame proposal. Additionally recovers auxiliary-place trace from finitely many `tr(A T^j)` using a common zero-constant polynomial on logarithmic spectral values, including repeated eigenvalues and nonnormal `T`, rather than all mixed powers.
- **newton_torsion_simplification**: Minimal weighted Newton coefficient plus tensor divided differences and harmonic Gauss-valuation averaging gives one common primitive shell and singly exponential level ceiling, uniform in dimension/degree. Future questions already cover exact denominator optimization, positive-excess total budget, treating all powers without multiplying tests, and analytic power series.
- **orbital_theta_exchange**: Normalized orbital sections, primitive-frame projection, and finite twisted-coinvariant certificates yield canonical complementary-frame matching for arbitrary full-rank Schwartz-Bruhat data and algebraic linear functionals. Future directions cover finite quotient implementation, simpler subsequent vanishing, and Grassmannian packaging.
- **projective_incidence_grh**: Projective point-hyperplane incidence Gram identity, positive-type stabilizer-coset mass, Hilbert-valued mixing, and exact projective kernel counts replace additive Fourier/orthonormal/tensor second-moment bounds. Gives corank-tail estimates. Future directions include replacing vector-fixer maximization and using tails instead of charging each singular minor fully.
- **proof_simplifications**: Auxiliary-prime selection by two Dirichlet polynomials and quadratic large sieve; elementary Fourier completion variant; direct smoothed Perron contour shift at far cutoff; direct ramified-source rank recurrence.
- **rh-simplifications**: Quadratic large sieve, finite weighted cyclotomic interpolation, affine missing-dimension recurrence, explicit determinant-to-Landau assembly. Generic moment obstruction and automorphic improvement questions are also addressed.
- **rh_sparse_theta_proof**: Reciprocal-cutoff convexity permits fourth-power/dyadic meshes with quadratic mesh error; reciprocal-window averages and divergent good-prime families suffice. Gaussian second-moment twist selection. Future directions include shared fixed-length block data, extra congruence restrictions on auxiliary primes, and averaged volume estimates.
- **ribet_lattice_simplification**: Elementary-divisor/finite-dual certificates for relative Fitting cost, one determinant from the specialized constant lattice with actual torsion length, direct full-rank block theorem without precision padding. Future work explicitly includes unified main/character block constructors and a determinant-and-length-only local interface.
- **ribet_module_duality**: Identify functions with the dual of the finite evaluation module. Choose elementary-divisor generators once, lift one specialized determinant, and use exact scalar-torsion length. Direct Cayley-Hamilton on a quotient avoids polynomial adjugate. Future directions include crystalline colength reuse and multilinear coefficient quotients with ideal-membership cautions.
- **shorter-theta-lift-proof**: Jacobi Gram/elementary short quadratic-character estimates, smooth Poisson completion, or quadratic large sieve select twists. Direct ramified-source spanning, classical PNT at far cutoff.
- **signed_theta_gain_simplification**: Separate signed local divisibility gains from colength losses. Product formula for one fixed determinant removes rounded global rational normalization, improving final budget. Future work already includes rank-weighted level loss, exterior-power gauge/colength, paired-only twist integrality, more precise local lower-height loss.
- **theta-lift-simplifications**: Integral flag-adapted pivot basis lets one take one row from each clearing operator; also simplifies compressed determinants. Denser finite-field labels and explicit paraboloid/digit sparse places replace primitive labels and sphere selection.

Two later historical mechanisms absent from the 56-row inventory are also explicitly recorded in newer current packages:

- **grh-signed-flag-extrema**: signed flag orbit extrema for a real formal-degree estimate, sharp-minor and CM homothety changes. Recorded in `grh_adelic_minima_and_cm_periods/checks/proposal_comparison.tsv` and `grh-tuple-packing-and-minors/sources.md`; not independently primary-read here.
- **grh_link_stabilization_82d756a**: correction of isotropic lifts and an ambient bordered Gram stabilization for a lattice discriminant. Recorded in `grh-tuple-packing-and-minors/sources.md`; not independently primary-read here.

## Safeguards for assessing a new proposal

1. Preserve exact main-term calibration: the leading covolume term must cancel, so unspecified positive constants in CM periods, discrete-series formal degrees, or Rallis/Siegel--Weil normalization are not enough.
2. Preserve near-full rank and translation budget, not merely a nonzero/large image. Historical rank proposals explicitly already cover centering and actual-deficit completion.
3. Preserve integral projection denominators and one twist family simultaneously across all necessary eigenlines; characteristic-zero trace identities do not supply this.
4. A full determinant lower bound alone does not control an almost-full minor: compensating very small and very large singular values are a counterexample.
5. Any new residue/lattice argument must name the object counted: generated submodules, row kernels, rational subspaces, fixed-Gram genus classes and finite-place neighbours all have prior targeted proposals. A change in vocabulary is not novelty.
6. Do not remove quantitative prime-location machinery merely because the far remainder now uses adaptive selection. Auxiliary primes still have modulus-dependent location requirements.
7. The cup proposal does not remove safe-path arithmetic. Algebraic endpoint safety and Frobenius exactness alone cannot justify that deletion.
8. Module import closure is not a declaration dependency or achieved deletion measurement. Components sharing generic infrastructure may remain used elsewhere.

## Residual search directions (not established proposals)

A completely new large simplification is most likely to be found by weakening an untouched **consumer contract**, not by reoptimizing the final inequality or by renaming one of the densely covered theta/Fourier/Hecke shortcuts. The source still has substantial foundational clients in etale/coherent cohomology, comparison maps, class field theory, Shimura integral models and Kisin modules. The present exclusion inventories do not themselves rule out client-specific constructions there, but replacing them requires a complete argument and an exact preservation of local crystalline and trace contracts; an appeal to a larger external theorem is not a proven shortening of a self-contained Lean development.

Another bounded target is the first-minimum-to-short-basis adapter in `Lib/Adelic/Reduction/FirstMinimumShortBases.lean`. The existing minima proposal attacks the second-minimum theorem, whereas short-basis transference and trace-dual coordinate adapters remain distinct. However the generic transference argument itself is already compact, and the trace-lattice historical proposal is nearby, so this is at best a source boundary to inspect, not a warranted claim of significant or novel savings.

No complete new simplification was established by this exclusion audit alone. Any selected concrete mechanism should be tested against this map and the nearest primary prior report. The later weighted-cover follow-up below performs that comparison.


## Follow-up: weighted one-gauge summation candidate

This candidate was investigated after the initial exclusion census. It concerns the analytic summation layer in `New/Spanning/Frames/Shells.lean`, its finite adapter in `FiniteShells.lean`, and its real adapter in `RealShells.lean`. It does not replace the retained finite-depth or real-depth geometric estimates.

### Exclusion result

No current package or historical mechanism inventory examined proposes this common weighted-cover abstraction, replacing dyadic finite-place denominator regrouping by the ideal Dirichlet series, or using a single clipped root to avoid the near/remote summation split. Search hits for `FiniteShells` in current packages are source dependency maps, not replacement proposals. The row/corank package uses dyadic shells for a different lattice-counting consumer; the tuple-packing package simplifies an upstream ideal-zeta bound and does not change this analytic summation layer.

The closest historical package is `grh_archimedean_simplification`. Its primary report was subsequently fetched and inspected at commit `f05a07be3bda29ddd100931fdb4bb28aeeaaa52b`, path `Analysis/GeneralizedRiemannHypothesis/docs/proposals/grh_archimedean_simplification/report/report.tex`; blob SHA `35666749771a31f7be3917d6d17f10dacb1e20b5`. The exact historical source link and blob above identify the reference; its original text is not repackaged here.

That report preserves the public `hasDeepVector_of_notMem` conclusion exactly. Its balanced-set argument replaces the old RealShells lines 311–369 and the exact real-depth computation in RealPlaceGauge lines 1186–1329 at its own pin, while explicitly retaining generic inverse-volume depth and `Depth.lean`. Its Gaussian common-kernel moment argument is a different upstream consumer. Thus the proposed common summation layer remains after those changes are assumed implemented. Count no savings from those prior target regions. The report expressly excludes the principal-lattice/ideal finite-depth calculation from its deletion claim.

### Independent upstream antecedent

The upstream compact edition at commit `72fead102f663d5c7a407964a13dc0cf9d977207` already proves the finite bound by direct ideal-zeta summation: `grh-compact/src/New/Filling/TopFloor.lean`, theorem `lintegral_shells_le`, lines 275–329. It uses the existing generic `lintegral_le_idealZeta_mul`, chooses a root `sigma^(400 n^2) = md(c) Lambda^((10 n + 1) 99 n)`, and uses the clamped gain `min(min(sigma,1),e)`. It integrates the depth argument directly. This is an existing mathematical antecedent and must be attributed; do not claim the finite-place shortcut alone as an original discovery.

The compact real-place proof in `New/RealPlace/ComplexShells.lean`, `formConst_mul_lintegral_le`, lines 62–117, instead sums successively growing gauges directly using a geometric series. A common weighted one-gauge cover theorem, with ideal-zeta weights in the finite adapter and geometric weights in the real adapter, is a possible additional synthesis. It must be presented with explicit adapter proofs rather than as “use the compact edition.”

The generic `lintegral_le_idealZeta_mul` itself already exists in the full analyzed source at `Lib/SiegelWeil/Mass.lean:244`; its proof extracts countability from finiteness of the sum of positive inverse-index weights. Reusing it is not a new theorem or a savings claim.

### Gross scope and cautions

At the analyzed full pin, Shells.lean has 283 physical lines, FiniteShells.lean has 730, FiniteDepth.lean has 548, RealShells.lean has 737, Gains.lean has 1011. Merely replacing finite dyadic grouping removes only about 77 lines plus changes the cover adapter; the shared Shells file remains needed by RealShells, so that narrow change has an estimated 50–100-line net payoff at most. The common-cover synthesis can target the entire shared Shells abstraction only after both actual callers are rewritten; fresh generic lemma and adapters must be subtracted. Do not count all FiniteDepth or all RealShells as deletions.

All per-ideal gauges satisfy `loss <= Lambda H^2` at `H = cardQuot J`, and each real shell already uses a singleton auxiliary gauge. This is the concrete reason a finite-cover cardinality field in IsShell may become unnecessary. The same geometric depth input supplies the clipped gain. With single-gauge growth exponent `b = 50000 n^2`, depth root denominator `c = 400 n^2`, depth scale `d = 1200 n^2`, and weight exponent `kappa <= 9 n`, the exponent cost `c(b+kappa)` lies well inside the current `9*10^7*n^4` margin. The source public bounds should therefore be preservable without changing endgame parameters. This is a mathematical budget observation, not an integrated Lean build result.
