# Proposal exclusion audit

This audit concerns the refreshed local source mirror at ProveIt commit
`250b88588f2c0baa9d32559c474f2b5b1b8dec33`. The mirror was refreshed from the older checkout
`9f4baafefb9e7b63eddc520f55747daf0ed20623`. The independent comparison below
checks the local proposal bytes, while the accompanying source manifest records verification against remote Git blob identities.

The refreshed proposal tree has **16 directories**. All 113 inventoried text
files in the earlier 13-directory checkout are unchanged; 28 text/evidence
files were added in three new directories, for 141 inventoried text files.
`current_proposal_manifest.json` records the exact comparison and hashes.
Counts such as 14, 50,
56, and 57 inside prior reports concern different pins and different objects;
they must not be conflated. `baseline_proposal_manifest.json` records 113 text
and evidence files. `baseline_historical_exclusions.tsv` transcribes the 56-row
current/historical mechanism inventory from the direct-neighbour report,
preserving its provenance and review-depth caveats.

## Current dossiers

| Directory | Mechanism already proposed | Scope/limitations relevant to exclusion |
|---|---|---|
| `dirichlet-grh-prime-windows` | Replace tall-strip Dirichlet analysis by a small zero-free disk and one real Euler-product anchor; use a fixed-order signed sine test for logarithmic prime windows. | Includes long-window arbitrary-start prime mass; finite Fourier-moment cancellation; does not eliminate all distribution input. |
| `grh-cartan-translation` | Homogeneous triangular basis or marked cyclic translation gives Cartan-fibre exactness; pointed-tuple/frame bijections replace subgroup induction. | Includes prime-to-p stabilizer cutoff, both exactness terms, infinite coefficient modules, and exact order-two obstruction. |
| `grh-proof-simplifications` | Bordered determinant for Selmer twisting polynomial; count Hecke generators by translated lattices and unit partitions; exact individual-factor Frobenius weight identity. | Three separate proposals; omitting the last two would miss occupied space. |
| `grh-tuple-packing-and-minors` | Count sublattices by many generating tuples through squared-modulus residue rank; principal minor estimate by mixed-norm matrix words. | Covers finite quotient torsion, local residue probability, trace-log passage on paper; no integrated Lean port. |
| `grh_adelic_minima_and_cm_periods` | Short-vector residue/flag count gives successive-minima bound using round balls; Gaussian-row Mellin–Poisson expansion gives CM period normalization. | Includes polydisc-compatible form and analytic majorants. |
| `grh_cup_transgression_review` | Universal quotient-valued cup homotopy, safe-edge/path transport, and additive Frobenius descent. | Arithmetic safe paths, topology, period-ring fixed constants, and local estimates remain; explicit countermodels prohibit deleting them. |
| `grh-cyclic-polynomial-and-twist-sums` | Exact cyclic spherical Hecke polynomial `P/gcd(P,q^-N P(qX))` from a rank-one Gram perturbation and scalar resolvent; alternative companion-matrix proof; multiplicity reflection and ambient orthogonality follow. Independently, a positive finite Fejer weight uniform modulo every relevant period replaces incomplete Jacobi sums. | Starts after the already proposed Bernstein/Hecke recurrence construction. Includes repeated roots, common multiplicities, finite support reflection, full pro-p test space, and dyadic theta-series adapter on paper. Do not present rank-one cyclic spectral factorization or discriminant-variable finite Fourier weighting as new. |
| `grh-theta-addition-review` | Exchange the free variables in theta addition and compare the two-jet to recover coordinates; diagonal derivative gives the unsquared duplication law without a fourth-root phase. Average even sections under the involution. Companions give ordinary-point monomial basis and discriminant-dependent ultrametric quartic norm certificates. | Includes a measured 119-line candidate patch, eight retired names, source-shaped Lean fixtures, characteristic-two safeguards, ordinary-point leading-order independence, and Bezout/valued-field forms of good-reduction bound. Full project integration remains open. |
| `grh-weyl-duality` | Append reversed columns to a flag; one block determinant constructs integral complementary-weight Weyl duality rows and proves exact two-frame Gram isometry. | Replaces 223-line signed ambient tensor construction; includes upper-triangular weights, integer inverse with sign, arbitrary enumerations, multiple places, and exact determinant twist. Compact-edition direct rows are credited antecedents. |
| `grh_kummer_simplification` | Form Kummer characters on full cyclotomic kernel, differentiate first, then form commutator cocycle; optional single-scalar finite eigenlift. | Preserves actual local cocycle interface; local crystalline proof cannot disappear by restriction or invertibility at gamma. |
| `grh_quadratic_descent` | Orbit-product monic quotient reduces polynomial Hilbert 90 / twisted norm to one scalar descent; inverse remains over fixed coefficients. | Handles nonreduced quotients, characteristic two, moving input polynomial, mixed matrix roots, and zero divisors. |
| `grh_simplification` | Congruence-defined neighbour lattice and integral isometric section remove chosen unitary realization; compact average identifies vacuum. Independently, compact Weyl denominator plus torus Fourier reconstructs characters. | Distinct from older finite Weil vacuum-column shortcut, but both now excluded. Exact open-orbit/formal-degree normalization remains. |
| `grh_simplification_42fef19f` | Two-index sublattice zeta majorant after audited auxiliary-rank inflation; graded Cayley coordinates simplify Bessel-unipotent Haar; block-LDU alternative. | Simple substitution fails at old ranks; significant parameter/character/norm-budget redesign is included. |
| `grh_simplification_proposal_2e2be247` | Finite Hecke symmetrizer certificate, direct spherical averaging and minuscule Satake, tail-parahoric UU* identity eliminate partial-hyperplane interface; independent residue-projector lattice gluing. | Covers repeated roots, resonances, pro-p source domain, square-zero congruence gauge, and second consumer of partial-Hecke layer. |
| `grh_weighted_cover_review` | One weighted cover with a gauge per piece and clipped-root interpolation replaces shared multi-gauge shells. | Finite ideal indexing and real dyadic pieces both treated; antecedent in compact edition is acknowledged. |
| `rallis-intersection-count` | Unramified Rallis series counted by intersection quotient type; split index product and inert skew-Hermitian-form fibres; global summation. | Covers dyadic finite modules and exact unramified constants. Distinct from but overlapping target region with index-zeta/rank-inflation report. |

## High-risk near duplicates

Current reports retain detailed inventories of retired dossiers, many removed
because implemented. A proposal is not new merely because its directory has
disappeared. The following mechanisms and stated follow-ups are already occupied:

- centered orbital covariance, direct ramified-source spanning, and adaptive
  completion by rank deficit; direct exterior-power heights and rank-weighted
  colength are explicit future directions;
- CM norm-balanced theta products and reduction in the number of copies;
- mixed-radius, sparse, common-shell Newton, and bounded-power-series torsion
  interpolation, including simultaneous powers and exact denominator budgets;
- discrete Pieri-cone counts, orbit traces, threshold Smith decomposition,
  actual Smith-factor propagation, and elimination of averaging by perfect
  pairing as an explicit follow-up;
- Weyl-Fock Gram adjoints, branching calibration, scalar-height homogeneity,
  signed determinant gains, and exact matrix-chain crossing budgets;
- cofactor spectral filters, direct ordinary Frobenius determinant gaps,
  cyclic integral intertwiner modules, finite evaluation module duality,
  relative Fitting/annihilator costs, and specialized determinant lifting;
- Kisin unramified fixed-precision Frobenius prefixes/profiles, separate
  initial/depth/Tate-dual budgets, and finite theta Frobenius jet algebras;
- rational stationary-position/Krylov resolvents, combined quadrature nodes,
  interpolation-based Bessel dual completion, and Gram-section product bounds;
- canonical orbital theta exchange, finite twisted coinvariant certificates,
  deterministic/diagonal grid sweeps, and active-frontier representations;
- finite false-bottom Reynolds averaging, direct cuspidality in quotient
  representations, generic equivariant compact-support theorems, and compact
  cuspidal orbit-tube localization;
- common-kernel Gaussian moments, canonical negative frames and bordered Hua
  integrals, quotient QR densities, coherent Gaussian Weil kernels, Fejer
  Fock approximation, and convolution proofs of exact formal degree;
- finite Green/socle Mobius polynomials, Krylov additive Fourier transforms,
  projective incidence mixing, and Hermitian norm content-ideal densities;
- direct trace-lattice Siegel/height bounds, inverse-frame genus coding,
  integral cyclotomic field presentations, finite order/norm label tests,
  exact single-seed theta frames, finite Fourier grids, and inert elliptic
  polynomial unit-coefficient calculations;
- top/current-precision Selmer descent, fixed residue field, parity-restricted
  odd-Selmer integer, compact quotient Fourier sampling, and single-peak
  torus-invariant separation;
- adaptive signed far cutoff, finite real Taylor jets, fixed-order positive
  Laplace kernels, sparse reciprocal meshes, real samples/nearest poles,
  small-target twist selectors, quadratic large sieve, and direct Abel bounds.

## Methodological cautions from the actual reports

1. The retired `grh_coefficient_contraction` route had a dependent transporter
   mismatch; its apparent root-or-zero coefficient budget cannot be reused
   without fixing that exact defect.
2. Full determinant or complex spanning estimates do not control an
   almost-full arithmetic minor/index. Missing-direction and elementary-divisor
   information must survive a proposed global shortcut.
3. Trace/Newton identities do not prove integral-subalgebra membership without
   denominators. Replacing Amitsur by a trace argument requires a new integral
   contract.
4. The unramified Frobenius-prefix shortcut does not delete the ramified
   recurrence. Explicit countermodels in prior reports rule this out.
5. A favorable cutoff chosen after fixing the arithmetic parameters is already
   the adaptive-cutoff proposal; qualitative PNT at the old parameter order is
   insufficient.
6. Simplifying Landau/Pringsheim alone is explicitly discussed as a small
   endpoint change and does not support a significant whole-proof saving.

## Review depth

I read the current README mechanism/status material, mathematical section
structure, detailed exclusion audit in the finite-Hecke report, and the full
56-entry mechanism/explicit-future-direction inventory in the direct-neighbour
report. I also read the complete main mathematical reports and independent
supplement in the three newly added dossiers (cyclic polynomial/twist sums,
theta addition, Weyl duality), including their integration/overlap sections.
I did not independently reprove every prior mathematical replacement or
replay its Lean. The historic inventory distinguishes primary and secondary
evidence; its secondary entries are conservative exclusions, not fresh primary
historical-source verification.

No genuinely new, proved substantial simplification follows from this audit
alone. Less-covered source regions appear to be foundational class field,
Shimura/cohomological, p-adic comparison, and automorphic base-change support,
but absence from this inventory is only a research lead, not novelty evidence.

## Candidate-specific follow-up checks

- A generic cyclic-Schwartz/compact-induction replacement of the bottom-of-tower
  block data must be compared closely with historical finite false-bottom
  averaging and orbital theta exchange. Their explicit follow-ups cover
  generic equivariant compact-support theorems and quotient representation
  cuspidality.
- The full current corpus has no distinct primary proposal for changing the
  construction or continuity of pseudorepresentations or a tame-pair
  Vandermonde-to-matrix-units argument. However the Kummer report explicitly
  warns that the trace-pairing construction of pseudorepresentations is
  **already present in the source**. It also rejects odd-rank restriction
  because even auxiliary ranks survive. Such a proposal must exhibit a
  different concrete construction, not repackage those existing arguments.
- Finite-label projectors that avoid Green classification must account for
  historical stable-subspace counts, primary-socle Mobius polynomials, and
  free level-map fibres, along with norm/order tests replacing primitive labels.
