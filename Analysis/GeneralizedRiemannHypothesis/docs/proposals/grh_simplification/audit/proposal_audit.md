# Proposal mechanism audit

Final proposal-audit pin: `5719b1e3620ac993a600a9fcd8ae28e6e6ace986`. Analysis-source pin: `065d677592940df3a48762d427d3efa6bd3acdef`. Scope is the user-specified `Analysis/GeneralizedRiemannHypothesis/docs/proposals` corpus. The final conservative exclusion union contains **56 packages: 15 current and 41 historical-only**. The machine-readable authority is novelty_summary.json / novelty_summary.tsv. The two snapshots are kept separate; the original analysis checkout was not silently moved.

## Audit depth and snapshot boundary

The initial pass below refers to the 14 packages at the analysis-source pin. A final freshness pass read both newly added packages at the proposal-audit pin; its conclusions and exact read depths appear near the end of this document. The new finite Weil package changes the novelty boundary materially: the simple supplied-unitary fixed-line/column shortcut is now excluded. The surviving strengthened candidate removes the actual unitary constructor itself.

All 14 directory trees at the pin were enumerated. The current packages were directly inspected at the primary-text level for their recommendations, mathematical mechanisms, interfaces, and/or relevant section structure, at the depths stated below. This is a novelty/exclusion audit, not an independent proof verification. In particular do not describe all main papers as read in full. The later local checkout was observed at `033bb93ec8e3b2fb979769457286b5c5c5faded1` with 13 directories after removal of `grh_direct_convolution_2026-11-28`. That mechanism remains excluded.

The coherent-kernel package contains a 50-row historical/current exclusion inventory. All mechanisms in it were reviewed as secondary historical evidence. Adding the four current packages absent from that inventory gives a conservative union of **54 named proposal packages** (14 current at pin, 40 historical-only at pin). Removed proposals and their explicitly listed future directions remain excluded. That initial inventory pass did not fetch historical primary papers. Subsequent targeted followups independently retrieved and read relevant primary sections of three historical packages: orbital_theta_exchange, grh_coefficient_contraction, and GRH_false_lift_averaging_proposal. Their exact read depths and immutable Git blob identities are recorded below and in finite_heisenberg_overlap.md. The other 37 historical-only packages remain secondary-only in this audit; any earlier inventory's claimed primary read is attributed to that inventory, not to this review.

## Primary mechanism exclusions at the initial analysis-source pin

### grh-characteristic-polynomial-filters

**Primary texts:** grh_simplification_report.tex.

**Occupied mechanism:** Normalized characteristic-polynomial cofactors acting directly on the original vector spaces replace joint generalized-eigenvector constructions in auxiliary operator-pair algebras. Applications: twisted eigensystem transfer, eigenfunctional-to-eigenvector, finite-word certificates, optionally the unitary spanning consumer. Independent Abel truncation replaces a three-lines growth proof.

**Depth:** Primary recommendation, architecture and section headings read; theorem/interface passages inspected; no independent full-proof verification.

### grh-parahoric-fock

**Primary texts:** parahoric.tex; fock.tex; integration.tex.

**Occupied mechanism:** Finite GL line/hyperplane stabilizer averages and a single projective return probability give E_P E_H = q^(-n) id + (1-q^(-n)) E_G on P-fixed vectors, hence the exact local T+ T- relation and adjointness. Signed-circle Fejer averages give one finite-degree contraction sequence converging in every finite weighted L1 moment, plus unweighted Fock density. Uses the existing Heisenberg reproducing identity, without replacing the Heisenberg construction.

**Depth:** All three mathematical/interface inputs read in full, plus README and audit headings. No proof replay.

### grh-trace-lattice-simplifications

**Primary texts:** README.md; lattices.tex; lattice-port.tex; cayley.tex; record.tex.

**Occupied mechanism:** Euclidean trace-lattice covolume and box packing prove Siegel witnesses and stronger complementary-rank subspace counts, compatible with an older finite residue-row lattice count. Separately compute compact unitary Haar mass in its Cayley chart using one integral/recurrence.

**Depth:** Primary README read in full; all mathematical section headings and integration descriptions inspected. Not an independent proof audit.

### grh-two-simplifications

**Primary texts:** README.md; report.tex; genus.tex.

**Occupied mechanism:** Additive Fourier transform of conjugacy-averaged Bessel character equals normalized count of vectors with an independent Krylov list; calculate compatible-basis multiplicities. Paired-place character has hook shape, so finite additive Plancherel supplies improved finite residue-group moment bounds. Separately inverse-frame residue codes inject fixed-Gram definite unitary genus classes, removing bounded adelic approximation.

**Depth:** Primary README read in full; report/genus mechanism and section interfaces inspected. Not an independent proof audit.

### grh_adaptive_far_cutoff

**Primary texts:** report.tex.

**Occupied mechanism:** Freeze arithmetic ranks/number field/sparse places first, then select one favorable signed remote cutoff in [U,2U]. Fixed-rate Gamma average, local Laplace analyticity, Cauchy derivatives, exponential tails and rounding replace pointwise quantitative PNT control. Independent Gaussian proof included.

**Depth:** Primary abstract and mathematical/source section structure inspected; known mechanism retained conservatively.

### grh_coherent_kernel_proposal

**Primary texts:** coherent_kernel_simplification/README.md; coherent_kernel_simplification/audit/exclusions.csv.

**Occupied mechanism:** Evaluate real Weil action once on exponential generating vectors. Extract polynomial action, infinitesimal action and harmonic matrix coefficients from one Gaussian block kernel. First Lean port retains norm-level differentiability and identifies derivative using continuous point evaluation.

**Depth:** Primary README read in full. The complete 50-row historical exclusion CSV read; kernel main proof not independently verified.

### grh_direct_convolution_2026-11-28

**Primary texts:** report.tex.

**Occupied mechanism:** Retain scalar minimal-idempotent correlation identity. Derive sharp scalar Schur/convolution bound by adjoint-Fubini and Cauchy-Schwarz; transfer exact norm identity to original quotient. Remove orbit-family, double span induction, closure and Lp embedding. Exact formal-degree constant is preserved; this is not a new computation of formal degrees.

**Depth:** Primary recommendation, exact contracts and surrounding proof location read directly. Full proof not independently verified. Present at pin, removed from later local HEAD but remains excluded.

### grh_finite_jet

**Primary texts:** README.md; report.tex.

**Occupied mechanism:** Assume adaptive-cutoff architecture, widen cutoff log-window to [A,A^2], use fixed-order positive binomial/exponential density p_(N,t)(v)=N t exp(-t v)(1-exp(-t v))^(N-1). A finite difference of real Laplace samples and fixed Taylor jet cancels low degrees. Elementary tail control selects favorable signed cutoff, replacing growing-order Gamma/Cauchy obligations.

**Depth:** Primary README read in full, main theorem/source sections inspected. Historical real-sample kernels credited and excluded too.

### grh_flag_density_simplification

**Primary texts:** grh_haar_factorization/report.tex.

**Occupied mechanism:** Replace signature-specific coordinate Jacobians by determinant on quotient of complex matrices by upper triangular real-diagonal algebra. Use complementary Haar factors, a normalized triangular cutoff, and unique positive QR to derive both indefinite open-orbit integration and compact-Levi complexified invariance. Exact Haar normalization retained.

**Depth:** Primary recommendation, stages, source footprint, consumers, common linear algebra read directly. Remaining section structure inspected; not proof certification.

### grh_quadric_density

**Primary texts:** README.md; quadric_density.tex.

**Occupied mechanism:** Condition Hermitian norm on half the coordinates after hyperbolic pairing. Conditional Haar law lives on their content ideal; mean content index gives ideal-zeta density bound. Scalar modulus and continuous disintegration extend to every fiber; optional exact even-rank densities. Reuse existing content theorem or prove bilinear law directly.

**Depth:** Primary README read in full; source integration and mathematical conclusion inspected. No independent Lean replay.

### grh_simplification_proposal_2e2be247

**Primary texts:** grh_simplification_report/report.tex; grh_simplification_report/sections/02_hecke.tex; grh_simplification_report/sections/02b_chain.tex; grh_simplification_report/sections/03_gluing.tex.

**Occupied mechanism:** Explicit finite-Hecke identity (product over i<j of (X_i-a_j))(sum T_w)v=(product over i<j of (q a_i-a_j))v, proved by parabolic recurrence, gives spherical nonvanishing/eigenvalues without distinct roots. Companion UU* tail-parahoric Gram identity replaces partial-hyperplane dual-lattice root chains. Independent local gluing uses D=P+pi(1-P), B=pi P+(1-P), graph matrix and square-zero congruence gauge.

**Depth:** Initial primary abstract and detailed section headings/interfaces inspected. Targeted followup read section 03_gluing.tex in full and the mathematical identity, source scope and retirement passages of 02b_chain.tex. No Lean proof replay.

### grh_simplifications

**Primary texts:** sections/overview.tex; sections/arithmetic.tex; sections/analytic.tex; sections/integration.tex.

**Occupied mechanism:** Full matrix span makes integral DVR intertwiner module cyclic. Determinant discrepancy at ordinary Frobenius bounds its length, removing special scalar-cyclotomic Frobenius witness/common-root-power field; inertial scalar remains. Socle character supplies rank-one finite character dual adapter. Independent finite Abel growth proof removes remaining three-lines interpolation.

**Depth:** Primary overview read in full, arithmetic/analytic/integration section interfaces inspected. Full proof not independently replayed.

### shorter-theta-lift-proof

**Primary texts:** README.md; shorter_theta_proof.tex.

**Occupied mechanism:** Jacobi Gram/elementary short quadratic-character estimates, smooth Poisson completion, or quadratic large sieve select twists. Direct ramified-source spanning, classical PNT at far cutoff.

**Depth:** Primary section-level mechanisms inspected; preserved conservatively. Full proof not rechecked.

### signed_theta_gain_simplification

**Primary texts:** README.md; signed_theta_gain.tex; FORMALIZATION.md.

**Occupied mechanism:** Separate signed local divisibility gains from colength losses. Product formula for one fixed determinant removes rounded global rational normalization, improving final budget. Future work already includes rank-weighted level loss, exterior-power gauge/colength, paired-only twist integrality, more precise local lower-height loss.

**Depth:** Primary README read in full and section/future-work mechanisms inspected; full proof not rechecked.

## Historical mechanism exclusions (secondary evidence)

Initial source: `grh_coherent_kernel_proposal/coherent_kernel_simplification/audit/exclusions.csv` at the review pin. The entries in this section preserve that secondary inventory, including its attributed review depths. Three entries were later upgraded by this review's targeted primary reading, as documented in the followup section below. Explicit future-work passages remain exclusions. An earlier inventory's statement that it read a primary report is not a claim that this audit did so.

### GRH_false_lift_averaging_proposal

Replace bottom-of-tower shrinking cosets/local-constancy limits by one finite vector-valued Reynolds average. Stabilizers annihilate the bad locus; good compact support decomposes into finitely many block-datum orbits. Future directions explicitly include a generic equivariant compact-support theorem, direct cuspidality in quotient representations, and higher hyperbolic-plane support annihilation.

Secondary source locator: `grh_finite_jet/artifacts/proposal_exclusions.tsv; supplemented by current audit tables`. Earlier inventory's stated review depth: Historical secondary mechanism audit only; primary text not independently read in this session.

### bessel_dual_completion

Coefficient tails in Lagrange interpolation give explicit dual stationary Bessel vectors, a half-Gram isotropic correction and bounded conjugator; real product-rule bounds replace complex Schwarz estimates for the Gram section; compressed-power defect identity. No remote-cutoff selection.

Secondary source locator: `stationary_frames.tex; text/completion.tex; text/gram_jet.tex`. Earlier inventory's stated review depth: Current primary TeX/Markdown texts read; targeted full-text mechanism search; proofs not independently verified.

### centered_theta_lift_simplification

Center Hilbert-Schmidt orbit covariance, work directly on the ramified source, improve missing-dimension recurrence and translate cost, adapt completion to actual rank deficit. A nonadaptive product-of-contractions proof is also included. Future questions cover unified rank-height optimization, weaker orbital moment input, rank-weighted colength, and direct exterior-power height avoiding completion.

Secondary source locator: `grh_finite_jet/artifacts/proposal_exclusions.tsv; supplemented by current audit tables`. Earlier inventory's stated review depth: Historical secondary mechanism audit only; primary text not independently read in this session.

### cm_norm_theta_simplification

Replace rational-square cancellation by CM norm-balanced theta products. Two local cancellation factors at unramified primes and three at the ramified prime yield a uniform four-copy sharpness theorem instead of twelve copies, with compatibility padding. Retains the deep theta/formal-group estimates.

Secondary source locator: `grh_finite_jet/artifacts/proposal_exclusions.tsv; supplemented by current audit tables`. Earlier inventory's stated review depth: Historical secondary mechanism audit only; primary text not independently read in this session.

### cyclotomic-interpolation-and-theta-lifts

Mixed-radius tensor interpolation gives torsion selection uniform in dimension and degree, including simultaneous powers of one character and bounded power-series variant. Also direct ramified-source near-spanning. This is superseded quantitatively by the common-shell Newton proposal.

Secondary source locator: `grh_finite_jet/artifacts/proposal_exclusions.tsv; supplemented by current audit tables`. Earlier inventory's stated review depth: Historical secondary mechanism audit only; primary text not independently read in this session.

### discrete_hecke_simplification

Replace real Pieri-cone volume and Riemann sums by signed integer-lattice counts, permutation-cycle determinants, and monomial-orbit cancellation. Saturate bad Smith directions directly. Future directions include finite coefficient/Ehrhart replacement of power-packing, actual Smith-factor propagation, and multiblock variants.

Secondary source locator: `grh_finite_jet/artifacts/proposal_exclusions.tsv; supplemented by current audit tables`. Earlier inventory's stated review depth: Historical secondary mechanism audit only; primary text not independently read in this session.

### edge_hecke_simplification

Integral orbit trace plus scaled symmetric tensors replaces Schur-algebra invariant averaging and its adjointness calculation; threshold Smith decomposition/low-rank perturbation replaces supplementary generators and Nakayama bookkeeping. Future directions explicitly ask to eliminate the average via a perfect pairing and to avoid power-packing in the defect bound.

Secondary source locator: `grh_finite_jet/artifacts/proposal_exclusions.tsv; supplemented by current audit tables`. Earlier inventory's stated review depth: Historical secondary mechanism audit only; primary text not independently read in this session.

### gram_adjoint_simplification

Existing integral Weyl-Fock Gram identity `G H = h I` supplies an integral scaled gluing adjoint; paired-conjugation norms remove auxiliary frame counting. Optional comparison operator scalar becomes `n_aut h` rather than `n_aut h^2`. Discriminant-group exponent improvement is also mentioned.

Secondary source locator: `gram_adjoint.tex: sections 2-3 and 5; TeX 47-191,240-248`. Earlier inventory's stated review depth: Full historical primary main report read; retirement commit checked.

### grh-arithmetic-simplifications

One inverse-different element plus cyclotomic divided difference gives an exact +I frame correction with conductor-unit scalar; whole-block scaling and one linear form per edge construct Frobenius-null directions.

Secondary source locator: `grh_finite_jet/artifacts/proposal_exclusions.tsv; supplemented by current audit tables`. Earlier inventory's stated review depth: Historical secondary mechanism audit only; primary text not independently read in this session.

### grh-direct-period-groups

Apply Laplace period theorem directly on actual restriction/Bessel groups with explicit compact lifts; remove universal position group, surjectivity and measure transfer. Independent rational resolvent/Krylov chain constructs stationary position and all size bounds.

Secondary source locator: `grh_finite_jet/artifacts/proposal_exclusions.tsv; supplemented by current audit tables`. Earlier inventory's stated review depth: Historical secondary mechanism audit only; primary text not independently read in this session.

### grh-fourier-frames

Corrected finite Fourier blocks construct a short integral theta frame with bound coprime to the cyclotomic modulus; each block length detects only one prime. Companion results give archimedean height counting via two charts at every complex place and a block-column ODE bound for the discrete-series principal minor.

Secondary source locator: `grh_finite_jet/artifacts/proposal_exclusions.tsv; supplemented by current audit tables`. Earlier inventory's stated review depth: Historical secondary mechanism audit only; primary text not independently read in this session.

### grh-green-socle-simplifications

Weighted Mobius polynomial on primary socles gives Green values and degrees. Free level-map fibres give exact ramified dimension and short bases. Weierstrass cubic norm replaces two interpolations by a root count for integrality. No prime-remainder localization.

Secondary source locator: `cm/cm-section.tex; fibres/fibres.tex; green/green.tex; report.tex; verification.tex`. Earlier inventory's stated review depth: Current primary TeX/Markdown texts read; targeted full-text mechanism search; proofs not independently verified.

### grh-inert-prime-polynomial-coefficient

Prove the inert-prime unit coefficient of translated elliptic x by one finite residue-field polynomial substitution `t = z u^((p+1)/2)`, differential coefficient invariance, and a recurrence for coefficients of `(1+A X+X^2)^((p-1)/2)`. Replaces second derivative/ultrametric two-step induction; no inverse series or square root is needed.

Secondary source locator: `grh_finite_jet/artifacts/proposal_exclusions.tsv; supplemented by current audit tables`. Earlier inventory's stated review depth: Historical secondary mechanism audit only; primary text not independently read in this session.

### grh-two-precision-descent

Two-precision descent tests an active Selmer row only at top precision e and its least killing exponent a; excludes 0 union Za union Ze and terminates by lexicographic length/exponent. A fixed prime-to-ell root of unity replaces residue-versus-ramification growth. Quotient sampling reconstructs continuous positive pushforward densities from absolutely convergent Fourier coefficients on compact semilocal quotients, removing full-adele test extensions. One-peak diagonal-torus conjugation invariance supplies one holomorphic approximant instead of a circle family.

Secondary source locator: `single-peak.tex: sections 1-4; TeX 21-103; printed pages 1-3`. Earlier inventory's stated review depth: Relevant historical primary companion read in full; other package mechanisms from secondary audit.

### grh_archimedean_simplification

Full common-kernel projector plus Gaussian negative moments replaces selected orthonormal subframe and sphere-density estimate; balanced-set omitted-point area replaces exact realDepth; dual-column coordinates identify floor Haar measure directly.

Secondary source locator: `report/report.tex: sections 2-6; TeX 141-577`. Earlier inventory's stated review depth: Historical mathematical main report read in full; included ancillary verification.tex not read.

### grh_canonical_frame_proposal

Keep the unnormalized negative dual frame in `OneRealPlace`, its positive Gram matrix, and use a bordered Hua determinant integral. Two geometric certificates recover the exact current public constant. Removes specialized triangular orthonormalization.

Secondary source locator: `grh_finite_jet/artifacts/proposal_exclusions.tsv; supplemented by current audit tables`. Earlier inventory's stated review depth: Historical secondary mechanism audit only; primary text not independently read in this session.

### grh_coefficient_contraction

Compute the entire anchored two-modulus first-column gauge stabilizer. Its order is twist-independent; normalize the weighted transporter sum to root-or-zero values, yielding initial coefficient budget one and exact period-scalar cancellation. Secondary proposal replaces multiset-of-roots certificates by integrality plus conjugate bounds, retains size bounds only at the trivial twist, and flattens the terminal joint class contraction. Explicitly treats canonical/diagonal sweeps, endpoint counts, redundant initial coset, and active-frontier representation as already proposed.

Secondary source locator: `grh_finite_jet/artifacts/proposal_exclusions.tsv; supplemented by current audit tables`. Earlier inventory's stated review depth: Historical secondary mechanism audit only; primary text not independently read in this session.

### grh_diagonal_sweep_proposal

Deterministic minimum-coordinate strips replace arbitrary path search and strong induction. Charge only diagonal exchanges, obtain exact column product, and count initial and terminal endpoints at their actual ranks. Further questions include typed words, Fourier/support bounds, removing unused reflected initial coset, and using the savings to simplify parameter towers.

Secondary source locator: `grh_finite_jet/artifacts/proposal_exclusions.tsv; supplemented by current audit tables`. Earlier inventory's stated review depth: Historical secondary mechanism audit only; primary text not independently read in this session.

### grh_dual_fitting

Finite-length annihilator duality yields exact relative Fitting cost in one step. Specialize the actual relation lattice at zero and lift one determinant. Row-lattice/Morita packing gives exact block determinant with divisible coefficients. Future directions include one unified finite-torsion annihilator interface and reducing coordinate/gluing machinery.

Secondary source locator: `grh_finite_jet/artifacts/proposal_exclusions.tsv; supplemented by current audit tables`. Earlier inventory's stated review depth: Historical secondary mechanism audit only; primary text not independently read in this session.

### grh_exchange_sweeps

Canonical grid sweep with diagonal-only Fourier cost and exact column counts. Separately rescale triangle pairings and descent maps to make local commutation/adjoint laws unweighted, then telescope one scalar. Active-frontier path data and a categorical paired-diagram formulation are explicit future directions.

Secondary source locator: `grh_finite_jet/artifacts/proposal_exclusions.tsv; supplemented by current audit tables`. Earlier inventory's stated review depth: Historical secondary mechanism audit only; primary text not independently read in this session.

### grh_finite_grids

Choose shallow coordinates, extract the first surviving coefficient, and turn finite Hecke translation orbits into Cartesian grids by Frobenius/Vandermonde changes of coordinates. Root counting with multiplicity gives exact weighted depth bound. Companions count height-bounded Fourier frequencies using two charts at one finite place and replace principal-minor expansion by a block matrix flow.

Secondary source locator: `grh_finite_jet/artifacts/proposal_exclusions.tsv; supplemented by current audit tables`. Earlier inventory's stated review depth: Historical secondary mechanism audit only; primary text not independently read in this session.

### grh_frobenius_jet_simplification

Keep the raw integral exponent in the theta-product factorization. Replace its complete double-indexed coupling normal form by finite null-moment divisibility and a first-gradient unit-coefficient signature for inert sharpness. This is distinct from the translated elliptic coefficient theorem, now separately occupied by the inert-polynomial proposal.

Secondary source locator: `grh_finite_jet/artifacts/proposal_exclusions.tsv; supplemented by current audit tables`. Earlier inventory's stated review depth: Historical secondary mechanism audit only; primary text not independently read in this session.

### grh_frobenius_prefix_review

Unramified Frobenius descent at fixed final precision with finite/nonconstant jump profiles, clearing coordinates once at the end, gives improved mixed-annihilator budget. Its finite prefixes and thin windows are arithmetic, not finite Taylor jets of prime-remainder transforms.

Secondary source locator: `grh_finite_jet/artifacts/proposal_exclusions.tsv; supplemented by current audit tables`. Earlier inventory's stated review depth: Historical secondary mechanism audit only; primary text not independently read in this session.

### grh_green_character_simplification

Stable-subspace counts give Green degree and character identities. Free-orbit coordinates give exact ramified dimension and shorter generators. A Bessel commutator proves Haar conjugation invariance. No remote-cutoff selector.

Secondary source locator: `parts/bessel.tex; parts/ramified.tex; report.tex`. Earlier inventory's stated review depth: Current primary TeX/Markdown texts read; targeted full-text mechanism search; proofs not independently verified.

### grh_integral_field_presentation_proposal

A common two-generator integral presentation of the cyclotomic-quadratic field, coprime discriminants, and monogenic trace dual simplify ring generation/different. One reciprocal-polynomial derivative gives the phase. A Frobenius-orbit model centralizes prime decomposition/self-conjugacy, with separate nilpotent-sensitive ring congruences.

Secondary source locator: `grh_finite_jet/artifacts/proposal_exclusions.tsv; supplemented by current audit tables`. Earlier inventory's stated review depth: Historical secondary mechanism audit only; primary text not independently read in this session.

### grh_lattice_count

Finite residue-row annihilator counting replaces global corank lattice classification. Exact kernel index and geometric series yield consecutive ideal-zeta products; a separate full-rank class uses the annihilator ideal index. Targets LatticesOfCorank around276–658 while preserving the zeta endpoint.

Secondary source locator: `grh_finite_jet/artifacts/proposal_exclusions.tsv; supplemented by current audit tables`. Earlier inventory's stated review depth: Historical secondary mechanism audit only; primary text not independently read in this session.

### grh_order_tests_2026-11-27

Replace primitive finite-field labels by norm power tests plus one subgroup exclusion, retaining the common-root-power interface. Exact cyclic count and shorter union bound improve witness mass and bad-type loss. Several removed/older label bundles are also conservatively excluded.

Secondary source locator: `grh_finite_jet/artifacts/proposal_exclusions.tsv; supplemented by current audit tables`. Earlier inventory's stated review depth: Historical secondary mechanism audit only; primary text not independently read in this session.

### grh_real_samples_and_nearest_poles

Replace `IsPolar.landau` by finite differences from real samples, nonnegative Taylor coefficients, radial majorization, and a nearest-pole obstruction. Real-only transform and localized twist-selection contract. Future directions explicitly include fixed-point mollifier/real-axis selection and positive weighted averages avoiding bad real residues collectively.

Secondary source locator: `grh_finite_jet/artifacts/proposal_exclusions.tsv; supplemented by current audit tables`. Earlier inventory's stated review depth: Historical secondary mechanism audit only; primary text not independently read in this session.

### grh_simplification

Exact positive-power homogeneity of the actual consumer height and an additive scalar-cost calculus. One-vector Schur/commutant calibration replaces branching decompositions. Exact mixed-Gram recurrence and arbitrary matrix-chain crossing budget; determinants need no operator commutativity. Distinguish these mechanisms from generic triangle telescoping and Gram-adjoint proposals.

Secondary source locator: `sections_triangle.tex: mixed Gram subsection; TeX 4-68`. Earlier inventory's stated review depth: Relevant historical primary section read in full; remaining package from secondary audit.

### grh_stationary_position

One combined-node polynomial quadrature identity constructs stationary flag/isometry/compressed weight with rank-one correction; remove wrong-parity eigenvalues from uniform odd-Selmer integer via integer polynomial interpolation.

Secondary source locator: `report.tex: arithmetic parity is Bernoulli-character parity, not oscillator action`. Earlier inventory's stated review depth: Relevant historical primary report/arithmetic companion read for abandoned rank-parity candidate.

### grh_trace_hua_simplification_2026-11-27

Bordered Hua/canonical unnormalized dual frame overlaps the separate canonical-frame proposal. Additionally recovers auxiliary-place trace from finitely many `tr(A T^j)` using a common zero-constant polynomial on logarithmic spectral values, including repeated eigenvalues and nonnormal `T`, rather than all mixed powers.

Secondary source locator: `grh_finite_jet/artifacts/proposal_exclusions.tsv; supplemented by current audit tables`. Earlier inventory's stated review depth: Historical secondary mechanism audit only; primary text not independently read in this session.

### newton_torsion_simplification

Minimal weighted Newton coefficient plus tensor divided differences and harmonic Gauss-valuation averaging gives one common primitive shell and singly exponential level ceiling, uniform in dimension/degree. Future questions already cover exact denominator optimization, positive-excess total budget, treating all powers without multiplying tests, and analytic power series.

Secondary source locator: `grh_finite_jet/artifacts/proposal_exclusions.tsv; supplemented by current audit tables`. Earlier inventory's stated review depth: Historical secondary mechanism audit only; primary text not independently read in this session.

### orbital_theta_exchange

Normalized orbital sections, primitive-frame projection, and finite twisted-coinvariant certificates yield canonical complementary-frame matching for arbitrary full-rank Schwartz-Bruhat data and algebraic linear functionals. Future directions cover finite quotient implementation, simpler subsequent vanishing, and Grassmannian packaging.

Secondary source locator: `grh_finite_jet/artifacts/proposal_exclusions.tsv; supplemented by current audit tables`. Earlier inventory's stated review depth: Historical secondary mechanism audit only; primary text not independently read in this session.

### projective_incidence_grh

Projective point-hyperplane incidence Gram identity, positive-type stabilizer-coset mass, Hilbert-valued mixing, and exact projective kernel counts replace additive Fourier/orthonormal/tensor second-moment bounds. Gives corank-tail estimates. Future directions include replacing vector-fixer maximization and using tails instead of charging each singular minor fully.

Secondary source locator: `grh_finite_jet/artifacts/proposal_exclusions.tsv; supplemented by current audit tables`. Earlier inventory's stated review depth: Historical secondary mechanism audit only; primary text not independently read in this session.

### proof_simplifications

Auxiliary-prime selection by two Dirichlet polynomials and quadratic large sieve; elementary Fourier completion variant; direct smoothed Perron contour shift at far cutoff; direct ramified-source rank recurrence.

Secondary source locator: `fourier.tex; perron.tex; proof_simplifications.tex; spanning.tex`. Earlier inventory's stated review depth: Current primary TeX/Markdown texts read; targeted full-text mechanism search; proofs not independently verified.

### rh-simplifications

Quadratic large sieve, finite weighted cyclotomic interpolation, affine missing-dimension recurrence, explicit determinant-to-Landau assembly. Generic moment obstruction and automorphic improvement questions are also addressed.

Secondary source locator: `grh_finite_jet/artifacts/proposal_exclusions.tsv; supplemented by current audit tables`. Earlier inventory's stated review depth: Historical secondary mechanism audit only; primary text not independently read in this session.

### rh_sparse_theta_proof

Reciprocal-cutoff convexity permits fourth-power/dyadic meshes with quadratic mesh error; reciprocal-window averages and divergent good-prime families suffice. Gaussian second-moment twist selection. Future directions include shared fixed-length block data, extra congruence restrictions on auxiliary primes, and averaged volume estimates.

Secondary source locator: `grh_finite_jet/artifacts/proposal_exclusions.tsv; supplemented by current audit tables`. Earlier inventory's stated review depth: Historical secondary mechanism audit only; primary text not independently read in this session.

### ribet_lattice_simplification

Elementary-divisor/finite-dual certificates for relative Fitting cost, one determinant from the specialized constant lattice with actual torsion length, direct full-rank block theorem without precision padding. Future work explicitly includes unified main/character block constructors and a determinant-and-length-only local interface.

Secondary source locator: `grh_finite_jet/artifacts/proposal_exclusions.tsv; supplemented by current audit tables`. Earlier inventory's stated review depth: Historical secondary mechanism audit only; primary text not independently read in this session.

### ribet_module_duality

Identify functions with the dual of the finite evaluation module. Choose elementary-divisor generators once, lift one specialized determinant, and use exact scalar-torsion length. Direct Cayley-Hamilton on a quotient avoids polynomial adjugate. Future directions include crystalline colength reuse and multilinear coefficient quotients with ideal-membership cautions.

Secondary source locator: `grh_finite_jet/artifacts/proposal_exclusions.tsv; supplemented by current audit tables`. Earlier inventory's stated review depth: Historical secondary mechanism audit only; primary text not independently read in this session.

### theta-lift-simplifications

Integral flag-adapted pivot basis lets one take one row from each clearing operator; also simplifies compressed determinants. Denser finite-field labels and explicit paraboloid/digit sparse places replace primitive labels and sphere selection.

Secondary source locator: `grh_finite_jet/artifacts/proposal_exclusions.tsv; supplemented by current audit tables`. Earlier inventory's stated review depth: Historical secondary mechanism audit only; primary text not independently read in this session.

## Initial unoccupied-direction check (historical record; finite conclusion superseded below)

Keyword searches across the downloaded current TeX/Markdown/audit corpus found no proposed Stone-von Neumann replacement, finite oscillator/Heisenberg construction replacement, or formal-degree Laurent-polynomial identification. The parahoric package was then read in full to check the nearest apparent Heisenberg reference: it uses the old reproducing identity for real Fock density. The direct-convolution package preserves formal-degree constants and does not recompute them. This is evidence for candidate selection, not a global originality theorem. Any chosen candidate still requires a targeted nearest-neighbor comparison.


## Targeted followup: historical primary texts

The following are the only historical-only packages independently inspected at primary-text level in this audit. This upgrades the initial inventory; it does not retroactively turn other historical rows into primary audits.

| Package | Own primary read depth | Immutable primary identity |
|---|---|---|
| orbital_theta_exchange | Mathematical body and future directions, sections 1–7; formalization/interface inspected | Main TeX blob 9a41a032d2adb7981f03977e5e516dfee2685ae0; tree 40dbd1700b26a38d39774697fc5a09b10be5626e |
| grh_coefficient_contraction | Recommendation, generic weighted-transporter theorem, anchored stabilizer, source contracts, integration and future scope | Main TeX blob e41cf6215baa4d82ffe51bbad4bcabb8abd939b2; tree 6e9804a61b74f9c7f7a09f88935c61c398e01add |
| GRH_false_lift_averaging_proposal | Abstract, finite quotient setup, stabilizer annihilation, source scope and future directions | Main TeX blob da63bdc33219d07fb7ad2dca8f6cb936db0d7c00; tree 2997f2f8df40546614caee338c0dc460ba4bc704 |

The texts were stored under proposal_sources_historical for reproducibility. The exact mathematical overlap assessments are in finite_heisenberg_overlap.md. None was compiled or independently verified as a complete formal proof.

## Targeted followup: compact torus Fourier reconstruction

Candidate: replace the virtual-character / IsWeylFamily / Brauer-rule reconstruction layer in Character/MultiplicityOrbitalIntegral.lean by the compact Weyl transform, ordinary Fourier coefficients on the torus, integer coefficients from K-type multiplicities, and finite support by Bessel's inequality. Derive the needed Weyl integration identity from the existing integral of characters, the compact Weyl character formula and density of symmetric Laurent polynomials. Preserve the current OpenOrbitIntegral and FormalDegree normalization arguments.

**Novelty assessment:** no matching mechanism was identified in the final 56-package corpus. The two newly added primary reports were included in this followup. Targeted full-text searches covered Weyl denominator, Weyl alternant, compact character, Laurent reconstruction, virtualChar, IsWeylFamily, Bessel, ordinary Fourier coefficients and formal degree. The current finite Bessel/Krylov character package and historical Green-character packages concern finite general linear residue groups. The newly added Dirichlet_GRH_Weil_simplifications package uses equality in finite Bessel to saturate an already finite orthogonal column; it does not reconstruct a compact class function from integral ordinary torus Fourier coefficients. Fourier-frame proposals construct arithmetic theta vectors. The coefficient-contraction package concerns weighted finite orbit transporters. These are distinct contracts. Shared Fourier orthogonality and character theory are background tools, not claimed new mathematics.

**Read depth:** the candidate's source headers, IsOrbitalLaurent and IsConeSeriesMultiple interfaces, multiplicity theorem and existing reconstruction were inspected; nearest current proposal mechanisms were primary-inspected at the depths above; the 37 remaining historical-only mechanisms are excluded from secondary evidence. This is a comparative source audit, not a complete literature priority claim or a checked Lean port.

**Mathematical guardrail:** compact-Weyl antisymmetry is what cancels the Weyl-group cardinality in the conversion between ordinary Fourier coefficients and K-character inner products. Showing only that the cardinality times a coefficient is integral would change the finite-support threshold and the exact source adapter. No savings may be claimed from removing compact Weyl integration if an equally large theorem must first be introduced to recover it.

## Targeted followup: direct selfdual neighbour lattices and integral sections

The strengthened finite candidate defines the paired-place neighbour lattice by a residue hyperplane at one place and its exact conjugate-dual over-lattice at the mate, proves the selfdual reduction and fixed-vacuum-line theorem, and uses an integral linear section C=i+k c with C(M) contained in L. It thereby avoids constructing a unitary element g with M=g L0 for the translated zero-term calculation.

This is distinct from the residue-projector gluing package. Its section 03_gluing.tex explicitly keeps DividedLattice.exists_reducedInverse_eq to supply the unitary realization; it unifies divisor/allowed-column construction in GluedLattices. The companion UU* identity targets partialCosets/partialHecke and SphericalChainLemma in LocalGL. Neither changes NeighbourLattice or AdmissibleEvaluation to a section-based source interface.

Residue hyperplane/line duality itself is standard and not the distinct contribution. The additional source mechanism is the combination of direct selfdual lattice specification, a generic phase-correct Heisenberg fixed-line/reduction theorem, and the elimination of the unitary-realization interface. Ordinary Reynolds averaging, generic weighted-transporter sums, and the already proposed glued-lattice constructor savings remain excluded. The existing real Weil action, exact translation phases and arithmetic scalar conditions must be retained.


## Final freshness pass at 5719b1e3620ac993a600a9fcd8ae28e6e6ace986

The repository gained two proposal packages after the initial audit. Both were read at the primary-report level before finalizing the recommendation. The final tree has 15 current proposal directories: the original 14, minus the removed direct-convolution package, plus the following two. The conservative union therefore has 56 packages: 15 current and 41 historical-only. Four of those historical-only mechanisms have direct primary inspection in this audit (the three targeted historical reads above and direct convolution, read while it was current); the remaining 37 remain secondary-only. The supplied inventories' own claims of historical primary reading are not adopted as this audit's work.

### Dirichlet_GRH_Weil_simplifications

**Read depth:** README and complete report.tex; all of sections/fixed.tex, sections/oscillator.tex and sections/evidence.tex; the neighbour-witness patch and VacuumCoordinates.lean; the hypotheses and finite-saturation theorem of WeilColumn.lean. These source files were read directly. This audit did not independently compile the package or check every auxiliary artifact.

**Occupied finite mechanism:** The translates of the standard vacuum by representatives of gL/(gL intersect L) form a finite orthonormal list. The known vacuum coefficient and lattice index saturate finite Bessel's inequality, giving the entire finite Weil column with its exact coefficient, support and Heisenberg phases. Applying the same column calculation to rescaled representatives supplies semilinear Galois transport without an explicit quotient permutation. A fixed-line/coordinate-functional argument reuses this at the theta sharpness interface. All of these mechanisms are excluded from the new recommendation.

**Occupied neighbour interface:** The report explicitly uses the already supplied g = latticeUnitary and integral B0 = i g + k c. It proves gL0 is contained in the zero-term lattice, identifies the zero-term vacuum with a scalar multiple of U_g e, and uses the finite column. The proposed patch changes AdmissibleEvaluation accordingly. It bypasses the general arbitrary-splitting unitary-realization detour; the report counts 64 lines of general declarations outside that specialized argument. A new proposal must not claim those 64 lines as additional savings. The actual neighbourUnitary, neighbourCoeff, latticeUnitary and B0 constructions remain in this proposal.

**Occupied real mechanism:** Differentiate Heisenberg commutation in a direction adapted to the displacement. Ladder-operator bounds and iteration give polynomial tail decay with the symplectic norm exponent 2q, removing the older rank-dependent contribution. Its arithmetic specialization and real oscillator improvement are also excluded, even though they do not overlap the strengthened lattice recommendation.

### grh_compact_localization

**Read depth:** README and complete report.tex, including the exact-fibre polynomial conjugator, compact averaging, compact normalizer, orbit tube, finite cover, scope, validation caveats and novelty comparisons. Supporting source/Lean/audit artifacts were downloaded for reproducibility; their complete formal verification was not repeated.

**Occupied mechanism:** For a coprime characteristic-polynomial factorization, the primary projector supplies a primary plane. On one plane fibre, a cuspidal right translation is conjugation by an explicit polynomial Sylvester lift. Compact support bounds all such lifts inside one compact upper-unipotent subgroup. Averaging kills the exact fibre, and a compact-open subgroup normalized by that compact group yields a clopen orbit tube on which the average vanishes. A finite set of compact-group translates covers the support with constant multiplicity; an invariant distribution therefore annihilates the original function. Congruence graph cells offer a specialized realization. This replaces the noncompact fibre/Iwasawa/Levi-Haar cancellation route in CoprimeFactors and FibreIntegral. It is excluded in full.

## Final targeted comparison for the surviving lattice recommendation

The additional proposal is **direct selfdual neighbour-lattice data plus an integral section and its adjoint**, eliminating the actual unitary realization g. At the paired places it specifies a residue hyperplane lattice and its exact conjugate-dual over-lattice; elsewhere it retains the diagonal lattice data. It proves the needed Heisenberg fixed-line statement for an arbitrary compact-open integral selfdual lattice M, not only a lattice already presented as gL0. An integral section C = i + k c with C(M) contained in L then implies C*L contained in M by selfduality and gives the translated zero-term statement directly.

The fresh supplied-unitary proposal is the closest primary comparison. Its integral map is B0 = i g + k c, and its vacuum identification uses U_g e. The additional proposal removes that g and the preceding rank-one unitary constructor. Hence finite column saturation, character orthogonality, the ordinary fixed-line fact for gL0, and bypass of the arbitrary-splitting witness are inherited inputs or already occupied savings. The incremental change is the no-g lattice/section interface and its source consequences.

The older residue-projector gluing package is also nearby. It constructs D = P + pi(1-P) and B = pi P + (1-P), then explicitly retains DividedLattice.exists_reducedInverse_eq for a unitary realization. It does not eliminate the unitary-realization interface in NeighbourLattice or AdmissibleEvaluation. The companion UU* package concerns LocalGL partial-Hecke and root-chain identities. Historical Reynolds averaging, GL orbital sections and weighted transporter sums do not supply the phase-correct arbitrary-selfdual-lattice reduction or the section-adjoint translation interface.

This is a source-level distinction, not a claim that residue-lattice duality or Heisenberg averaging is new mathematics. A measured shortening must count only source declarations truly retired after the new supplied-unitary proposal is assumed implemented, and must charge the new general lattice and section adapters against those deletions. The full translation cocycle, integral hypotheses, arithmetic coefficient and away-from-the-selected-places condition remain proof obligations.

### Reproducible final records

- novelty_summary.json and novelty_summary.tsv: deduplicated 56-package union, both snapshot statuses, own review basis, mechanism and source.
- proposal_sources_fresh_manifest.json: 39 copied text/source artifacts from the two fresh packages, each checked byte-for-byte against its Git object and recorded with Git blob SHA and SHA-256.
- freshness_comparison.md: concise independent source comparison for the final recommendation.
