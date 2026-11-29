# Proposal exclusion audit

Pinned repository: VladimirReshetnikov/ProveIt, commit `cb598e155abe988e665222b7865f30f2c10bebef`.

## Coverage and interpretation

The current directory has 16 proposal packages, 31 TeX files and 30 Markdown files, totaling 876,050 bytes of this prose. `proposal_manifest.json` records every such file's exact Git blob and SHA-256. The matrix below identifies the principal mathematical mechanism in every current package, including companion sections that are easy to miss. Mathematical claims were compared using the reports, their principal proof sections, README files and exclusion inventories. This is a mechanism/consumer audit, not an independent proof replay of every prior report or its tests.

The 63-row exclusion inventory preserved in `inherited_exclusions.tsv` is from the existing `grh_simplification_42fef19f` audit. Its historical rows are secondary evidence: the primary historical reports have not all been independently reread here. These rows are conservatively treated as occupied ground. Their original provenance and reading-depth fields are preserved. Current folder membership has changed since that inventory; its status column describes the old audit, not this commit.

All line counts stated inside old proposals refer to their own historical pins unless separately checked. A source region with 1,000 lines is not 1,000 lines of achieved savings. Most packages expressly leave adapters and full project builds open. The theta-addition package supplies two concrete patches but still disclaims a complete downstream build.

## Current mechanisms

### dirichlet-grh-prime-windows

**Principal sources:** `prime-windows/prime-windows.tex`.

**Occupied mechanism:** Real Euler-product anchor and a small zero-free disk; fixed-order signed sine test selects auxiliary primes in arbitrary logarithmic windows; stronger prime-mass lower bound.

**Consumer:** Auxiliary-prime/analytic prime-window construction.

**Review caution:** The entire analytic window theorem is a paper proof; Lean checks only character anchor, principal anchor, and finite differences. It does not provide a completed project port.

### grh-cartan-translation

**Principal sources:** `report.tex`.

**Occupied mechanism:** Cyclic translation D=sum T_i with D^p=n; homogeneous triangular basis or marked nilpotent lift gives exact adjacent fibers; pointed tuple and independent-frame recurrences remove fixed zero point.

**Consumer:** Lib/General/Algebra/CartanMap.lean; CocycleCounts Cartan criterion.

**Review caution:** Retains admissibility, equivariance, multiplicative invariant including zero, and prime-to-p central subgroup. Generic augmentation argument alone was already source content; new mechanism is the explicit cyclic complex.

### grh-cyclic-polynomial-and-twist-sums

**Principal sources:** `report.tex; supplement.tex`.

**Occupied mechanism:** On the actual spherical cyclic space: rank-one Gram perturbation, resolvent determinant, exact minimal polynomial P/gcd(P,P_q), multiplicity reflection and root-chain cancellation. Companion: finite Fejer distribution has uniform mass modulo every needed discriminant period, replacing incomplete Jacobi bounds in theta second moment.

**Consumer:** LocalGL/Iwahori spherical-chain and quadratic-twist analytic estimates.

**Review caution:** Starts after the earlier finite-Hecke recurrence replacement. Keeps full pro-p Iwahori testing domain, does not assume ambient compressed operators invertible, and must retain primitive Gauss-sum norm for its separate caller.

### grh-proof-simplifications

**Principal sources:** `report.tex; sections/selmer.tex; sections/hecke.tex; sections/frobenius.tex`.

**Occupied mechanism:** One bordered determinant combines the tied Selmer minor at zero, genuine-torsion kernel injection, and exact line factorization. Direct ideal-generator shell counting proves Hecke continuation near 1. Corrected cyclic Frobenius weight gives exact endpoint telescoping; count p-divisible perturbation factors.

**Consumer:** New/Congruences/Selmer/Line and Untied; HeckeL/ContinuationAtOne; FrobeniusFactors.

**Review caution:** Finite cochain quotient and tagged row choices remain substantial adapters; Hecke continuation needs unit theorem and normal convergence and is not zero-free continuation; Frobenius perturbation must retain input-column correction and threshold constants.

### grh-theta-addition-review

**Principal sources:** `grh-theta-addition/report.tex`.

**Occupied mechanism:** Mixed elliptic theta addition and diagonal differentiation give unsquared duplication, avoiding translated degree-two and half-period phase computations. Even-part projection produces needed even polynomial. Companions give quartic norm/integrality and ordinary-point leading-order basis proofs.

**Consumer:** CM theta addition laws and parity projection; elliptic polynomial bases.

**Review caution:** Two source patches total 119 measured physical lines removed net before full project build; this is not an end-to-end validated port. Compact edition already contains important addition-law antecedents.

### grh-tuple-packing-and-minors

**Principal sources:** `report.tex`.

**Occupied mechanism:** Disjoint tuple-generation events over finite quotients prove all-rank sublattice zeta bound; squared modulus equalizes residue generation probabilities. Ordered two-crossing matrix-word estimate plus trace-log replaces principal-minor ODE.

**Consumer:** SiegelWeil/Mass ideal sum; Spanning/RemainingTerms/Discriminants and FillingLevel; real principal-minor estimate.

**Review caution:** Must account for torsion in local residue dimensions, preserve selected-place versions, and keep existing zeta uses elsewhere. Word argument does not assume commuting matrices.

### grh-weyl-duality

**Principal sources:** `weyl-duality.tex`.

**Occupied mechanism:** One appended-column block determinant creates integral duality rows; triangular semi-invariance gives integral coordinates; pair spanning frames to prove exact Gram identity; frame reflection yields signed integral inverse.

**Consumer:** Lib/GLn/Dual.lean; exists_isDualIsometry.

**Review caution:** Compact source already builds direct rows, so novelty is arbitrary-column determinant and direct Gram normalization. Preserve height-zero convention and D(w) sign; integral basis/coordinate adapters remain.

### grh_adelic_minima_and_cm_periods

**Principal sources:** `report.tex; mellin.tex; evidence.tex`.

**Occupied mechanism:** Count translated lattice points modulo powers of two along E-linear flag; use round ball or common rounding phase to obtain successive-minima bound. Gaussian row Poisson and Mellin integral yield exact CM Kronecker-limit value and derivative.

**Consumer:** Adelic Minkowski theorem; CM Kronecker limit and Chowla-Selberg normalization.

**Review caution:** Requires exact finite/archimedean Haar constants and full endpoint derivative B prime(1), not only residue of zeta. Source-integration cost and net savings unmeasured.

### grh_cup_transgression_review

**Principal sources:** `grh_cup_transgression/report.tex`.

**Occupied mechanism:** Quotient-valued biadditive cup homotopy; horizontal zero and vertical coboundary edge laws; finite safe-path additive transport; one Frobenius-difference correction descends a cup primitive.

**Consumer:** Local crystalline cup-product vanishing and Frobenius-correction argument.

**Review caution:** Actual source quotient is additive, not a general Witt(C-flat)-module. Topology, local vanishing, arithmetic safe-path estimates remain. Explicit bounded-torsion countermodel forbids dropping path hypotheses.

### grh_kummer_simplification

**Principal sources:** `report.tex; concise_replacement.tex`.

**Occupied mechanism:** Build ordinary Kummer characters on full cyclotomic kernel before differentiating; use universal group commutator identity to descend. Optional finite-level torsion eigenlift repaired by one scalar difference.

**Consumer:** Stickelberger/Kolyvagin cocycle construction and local compatibility.

**Review caution:** Using too small a cyclotomic subgroup loses local value. Local arithmetic theorem does not disappear. Pseudorep trace-radical construction already exists in source; odd ranks do not eliminate even auxiliary ranks.

### grh_quadratic_descent

**Principal sources:** `report.tex`.

**Occupied mechanism:** Quadratic finite-free cover with root-exchange involution and relative Hilbert 90; specialize common norm correction to all roots. Orbit-product fixed polynomial handles finite families; block-diagonal alternative weakens stable-charpoly bookkeeping.

**Consumer:** Lib/GaloisRep/Hilbert90/UnitaryGroups exists_isTwistedRoot_of_charpoly_eq; CongruenceLevelMatching.

**Review caution:** Must retain coefficientwise invariance, actual inverse/norm conditions, characteristic-two/nonreduced cases, global rational multiplier and support constraints. Relative norm surjectivity remains an input.

### grh_simplification

**Principal sources:** `grh_simplification.tex`.

**Occupied mechanism:** Define self-dual neighbour lattice directly by congruences; integral isometric section C=i+kc and adjoint evaluate zero term; compact averaging gives vacuum line without chosen unitary. Independent Weyl-denominator torus Fourier reconstruction replaces virtual-character layer.

**Consumer:** Finite neighbour/unitary construction; compact discrete-series character reconstruction.

**Review caution:** Earlier supplied-unitary finite Weil shortcut is excluded from savings. Exact Haar/formal degree normalization remains. Radial-Casimir shortcut explicitly rejected for missing absolute calibration.

### grh_simplification_42fef19f

**Principal sources:** `grh_simplification_review/report.tex`.

**Occupied mechanism:** Double ordinary-sublattice zeta majorant in easier stable range M>=4(n+1), with explicit auxiliary rank/weight redesign; graded Cayley coordinates for Bessel unipotent Haar; smaller block-LDU big-cell companion.

**Consumer:** Rallis neighbour-walk bound; Bessel Haar coordinates and big cell.

**Review caution:** Rank-only substitution fails for current m->3m->6m+1 chain. Must change carrier ranks, padded negative determinant exponent and all budgets. No full port or net line savings.

### grh_simplification_proposal_2e2be247

**Principal sources:** `grh_simplification_report/report.tex; grh_simplification_report/sections`.

**Occupied mechanism:** Finite-Hecke symmetrizer via parabolic recurrence, direct spherical averaging/minuscule Satake, tail-parahoric UU* Gram identity for root chain. Independent exact residue projector, graph and square-zero gauge unify glued lattices.

**Consumer:** SphericalExponents, HeckeDegrees, SphericalChainLemma; local glued-lattice constructors.

**Review caution:** Keeps positive-form/cyclic polynomial argument subsequently addressed by cyclic-polynomial package. Projector must preserve exact representative/Fourier data; common residual kernel is insufficient (Z/4 counterexample).

### grh_weighted_cover_review

**Principal sources:** `grh_weighted_cover/report.tex`.

**Occupied mechanism:** Weighted cover with one gauge per piece; finite pieces indexed by denominator ideals, real pieces remain dyadic; clipped-root interpolation absorbs height growth before summing.

**Consumer:** Gauge.IsShell and local frame estimate assembly.

**Review caution:** Compact edition already contains finite ideal/clipped-root antecedent. This is local refactoring, not dramatic whole-proof reduction. Preserve ideal exponents and real geometry; Stickelberger-only and small-prime Grunwald shortcuts rejected.

### rallis-intersection-count

**Principal sources:** `report.tex`.

**Occupied mechanism:** Fix intersection of self-dual lattices; complements are graphs of skew-Hermitian forms with exact fiber cardinal q^(half sum min lambda_i lambda_j); sum module types and combine conjugation orbits. Split orbit uses two ordinary sublattice indices.

**Consumer:** Unramified Rallis series absolute convergence/injectivity and selfdual-neighbour walks.

**Review caution:** Preserves original stable range M>=2n+1, unlike rank-inflation proposal. Need q>=4 from source hypotheses, exact inert half-exponent including characteristic two, two indices at split pair, nonempty-fiber condition.

## Strong exclusions beyond current folder names

Do not re-offer any of the following as a new main proposal merely because the corresponding package has moved out of the current directory:

- **Signed determinant/product formula, exterior powers, rank-weighted costs.** `signed_theta_gain_simplification`, `centered_theta_lift_simplification`, and related proposals already cover signed local gains versus colength, a fixed scalar determinant, avoiding rounded rational normalization, rank-weighted losses, paired-only twists, and exterior-power/height alternatives.
- **Analytic endpoint and cutoff.** The existing corpus includes direct Abel growth, real-sample/nearest-pole Landau, fixed-order binomial jets, adaptive signed Gamma or Gaussian cutoff, sparse reciprocal meshes, quadratic large sieve, Jacobi/Fourier completion, and weak localized twist contracts.
- **Spanning/second moments.** Centered Hilbert-Schmidt covariance, affine missing-rank recurrences, nonadaptive products of contractions, projective point-hyperplane Gram identities, Hilbert-valued mixing, corank tails, and direct ramified-source spanning are all occupied.
- **Frames, interpolation and theta coefficients.** Common-shell Newton torsion interpolation; shallow finite grids; mixed-radius interpolation; Gaussian coherent kernels; Heisenberg ladder tail decay; finite Fourier frames; CM norm-balanced four-copy theta products; coefficient-level inert Frobenius substitutions; and first-gradient/Hasse-derivative sharpness are all occupied.
- **Finite Hecke/Smith/integral coefficients.** Discrete Pieri/Schur lattice counts, orbit trace plus scaled symmetric tensors, threshold Smith saturation, characteristic-polynomial filters, divided-difference frame correction, and exact Frobenius-null frame directions are occupied.
- **Arithmetic congruences.** Cyclic integral intertwiner modules, ordinary-Frobenius determinant discrepancy, relative Fitting/determinant certificates, finite evaluation-module duality, two-precision Selmer descent, fixed-modulus Frobenius prefixes and trace reconstruction from finitely many `tr(A T^j)` are occupied.
- **Geometry and measures.** Canonical unnormalized dual frames/bordered Hua, exact flag density, compact-localized cuspidal cancellation, one-peak approximation, finite Reynolds averaging of false lifts, compact unitary Haar integration, and direct Bessel groups/stationary Krylov-resolvent constructions are occupied.
- **Exchange chains.** Canonical diagonal sweep, scalar renormalization of local commutation, active-frontier data, column counts and coefficient-contraction proposals occur in the inherited ledger. Some older coefficient-contraction shortcuts were later rejected for representative mismatch; that does not create an unoccupied mechanism.

## Novelty checks requested during this audit

### Fixed algebraic coefficient field in place of all complex-to-p-adic isomorphisms

No matching mechanism was found in the current proposal primary prose or its inherited inventories. The integral-field-presentation proposal concerns a concrete cyclotomic/quadratic field, not eliminating the universal complex-to-p-adic isomorphism family.

However, there is a real source obligation: `Lib/General/NumberTheory/PadicLimitsValuation.lean`, theorem `New.isAlgebraic_of_norm_complexToCp_le`, uses bounds under **all** field isomorphisms from the complex numbers to an algebraic closure of Q_l to prove that a scalar is algebraic over Q. `New/Reduction/Lattices/Heights.lean` calls that theorem for its scalar H. Replacing the isomorphisms by places of a fixed algebraic coefficient field first requires an independent algebraicity/descent theorem for the actual determinant and normalization. It is not an automatically equivalent reparameterization.

### Determinant-line adelic height abstraction

The broad scalar-product-formula mechanism and its exterior-power/rank-weighted variants are already explicitly proposed. A new API alone should not be sold as a new mathematical simplification. Additionality would require a newly proved consumer theorem that eliminates a distinct dependency not already targeted.

### Finite-precision pseudocharacter reduction

The existing Kummer audit explicitly rejects “construct pseudocharacters using the trace-pairing quotient”: `Lib/GaloisRep/Pseudocharacter/Pseudorepresentations.lean` already uses Newton identities, trace radical, minors, semiprimeness and Wedderburn. A materially weaker finite-precision consumer might still be a new project, but it must satisfy crystalline/Selmer/local-global contracts. The historical finite `tr(A T^j)` trace-reconstruction proposal and determinant-and-length-only Ribet interfaces must also be excluded.

## Assessment

The corpus is already unusually broad. The strongest valid novelty standard here is a distinct mechanism at a surviving consumer after prior proposals, with an explicit dependency deletion and unchanged quantitative contract. Mere changes of notation, introducing an abstract wrapper around the final determinant inequality, or reusing a classical alternative already present in the source do not meet it. Any new recommendation should state its integration status and avoid adding overlapping historical source windows as if they were cumulative savings.

## Targeted follow-up comparisons against historical primary reports

Two historical primary reports were retrieved through the GitHub connector after the initial matrix, specifically to resolve close novelty questions. These are direct primary-text comparisons, unlike the other inherited historical rows.

### Continuous Heisenberg/Weil construction from a minimal left ideal

The original `grh_direct_convolution_2026-11-28/report.tex`, retrieved at commit `065d677592940df3a48762d427d3efa6bd3acdef`, concerns `Lib/DiscreteSeries/Bessel/SchurBound.lean` and its spanning consumer. It retains a minimal-idempotent autocorrelation identity, applies two adjoint/Fubini energy identities and Cauchy-Schwarz, and transfers the resulting exact norm statement to the original quotient. Its 257-line deletion window is the Hilbert orbit-family and closure argument for this single bound. The report explicitly does not support whole representation-module deletion or thousands of lines of saving.

That proposal does **not** construct the continuous Heisenberg/Weil module as a minimal left ideal `Ae` in a twisted L1 convolution algebra, does not introduce a one-dimensional corner `eAe` API, and does not algebraize the entire superposition/intertwining/cocycle chain. Such a construction would have a distinct consumer and potentially distinct dependency deletion, provided the analytic bridge and all normalizations are supplied. Its broad minimal-kernel insight should credit the earlier report, and the old Bessel Schur window must not be included in additional savings.

### Selfadjoint decomposition in the weighted log-determinant identity

The primary `grh-characteristic-polynomial-filters/grh_simplification_report.tex`, retrieved at commit `2e2be247561b157e0c6fe9d2ac061a444865c54b`, has an optional positive-Hermitian simplification in `Lib/Weil/Unramified/SplitHecke.lean`: common eigenvectors span because their orthogonal complement is invariant under an adjoint-closed commuting family. It does not discuss `LineDeterminant.lean`, decomposition `A=H+iK`, or a weighted logarithmic determinant identity obtained from orthogonal eigenspaces of H and K.

The latter is therefore not a repeat of that identified mechanism at its consumer. It also differs from the historical `grh_trace_hua_simplification_2026-11-27` use of finitely many `tr(A T^j)` to recover an auxiliary trace. A shortening claim still needs a direct proof of the commutant-star closure, the required identity's linearity in A, and a port with actual retired declarations.
