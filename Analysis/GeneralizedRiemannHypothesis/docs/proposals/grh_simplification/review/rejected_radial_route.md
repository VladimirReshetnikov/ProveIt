# Radial quadratic-Casimir route: novelty and limitations

Snapshot: ProveIt commit `065d677592940df3a48762d427d3efa6bd3acdef`.
This is an independent feasibility and nonduplication assessment, not a checked Lean implementation.

## Verdict

The proposed algebraic radial-Casimir route is distinct from the mechanisms identified in the 14 current proposal packages and the 40 additional historical packages tracked in the exclusion inventory. It is mathematically promising as an alternative identification of the **normalized elliptic orbital character**. It does not, by itself, establish the exact formal degree for the repository's fixed Haar measure. Consequently a proposal claiming deletion of all of `OpenOrbitIntegral.lean` would currently be unjustified.

A modest retained calibration using one leading coefficient/one asymptotic ray is conceivable. It still needs the current open-orbit identity, its analytic continuation, and a decay estimate, unless a genuinely different calibrated integral is supplied. There is no demonstrated net source saving large enough here to select this as the principal proposal over the finite Heisenberg lattice reduction.

## Audit depth and nearby proposals

Primary current texts were searched for Casimir, radial, infinitesimal character, pole elimination/order, Laurent, Weyl denominator/alternant, formal degree, spectral rigidity, and the source filenames. Main mechanisms had previously been inspected individually. Historical scope is conservative: the 50-row historical inventory is secondary evidence, supplemented by independent primary reads of `orbital_theta_exchange`, `grh_coefficient_contraction`, and `GRH_false_lift_averaging_proposal`. Absence in this corpus is not a claim to have read every historical manuscript.

* **Flag-density simplification** is closest by source adjacency. Its primary report explicitly lists `OpenOrbitIntegral` and `CasimirEigenfunction` as consumers, but replaces coordinate Jacobians by quotient determinants, Haar factorization, positive QR and a compact cutoff. Its public consumers and open-orbit definition remain. A radial eigenfunction argument would be new relative to this proposal. Already-proposed Jacobian savings must not be credited again.
* **Direct convolution** preserves the exact formal-degree constant as input to a sharp scalar Schur bound; it does not compute that constant.
* **Coherent kernel** computes real oscillator Gaussian/generating-vector actions and derivatives; it does not reconstruct the discrete-series orbital character.
* The historical **one-vector Schur/commutant calibration** is a theta-gluing pairing normalization, according to its recorded mechanism, not a compact-torus radial-character/formal-degree argument.
* Historical **nearest-pole** concerns a Dirichlet-series/Tauberian Landau replacement, not root-hyperplane pole elimination for an Euler differential operator.

## What the pinned source actually supplies

1. `FlenstedJensen/CasimirEigenfunction.lean:802`, `casimir_dsCoeffSmooth`, says the matrix coefficient c_l is an eigenfunction of the gl_n quadratic Casimir with value |lambda|^2 - |rho|^2.
2. `Character/MultiplicityOrbitalIntegral.lean:786-845` supplies P = V_c D_-^(N+1) Theta, with N=4n^2, D_- the negative noncompact root product, and Theta = d_l integral_G c_l(g^-1 x g) dg. P is Laurent and has Weyl antisymmetry and `IsConeSeriesMultiple` data.
3. Thus F = V_c D_- Theta = P / D_-^N is a rational Laurent function with possible poles only at z_a=z_b.
4. `Rigidity/RepresentationsAndCasimirs.lean:119` defines the positive root cone by testing against all integer order-reversing functionals.
5. `Character/FormalDegree.lean:397-471` currently proves both the character identity and d_l times the compact lowest-K-type norm squared equals 1. The scalar is explicitly obtained from the open-orbit comparison and a low-coefficient vanishing statement; it is not an output of the character's abstract leading coefficient alone.
6. `FlenstedJensen/Defs.lean:197` defines d_l = (integral_G |c_l|^2 dg)^(-1).

## A sound algebraic pole lemma

Let R = C[z_1^+/-1,...,z_n^+/-1], E_i=z_i partial_i, and

    L = sum_i (2 E_i - (n-1))^2.

Suppose F belongs to R[(z_a-z_b)^(-1)] and L F = (sum_i l_i^2) F. Then F belongs to R.

Proof: at a prime q=z_a-z_b, suppose F has a pole of exact order m>0. Write F=q^(-m)u with u regular and nonzero modulo q in the localization at q. Multiplying L F by q^(m+2) and reducing modulo q gives

    8 m(m+1) z_a^2 u,

which is nonzero. Indeed sum_i (E_i q)^2 reduces to 2 z_a^2 modulo q, while the first-order and zeroth-order terms have smaller pole order. But q^(m+2) times the right-hand side vanishes modulo q. This contradiction eliminates every allowed prime denominator.

This is an exact algebraic statement; it requires neither a general regularity theorem nor higher Casimirs. The integer-shifted operator avoids half-integral exponents. The source's numerator exponent kappa satisfies 2 kappa_i = l_i+n-1, so its monomial is indeed an eigenvector with the stated eigenvalue.

## What remains to derive the character

The actual orbital function must satisfy the radial equation. The Casimir theorem for c_l alone is insufficient: one must justify commuting the differential operator with the noncompact conjugation integral and prove the radial formula with the exact group and sign conventions. Existing polynomial regularity makes the result rational on the regular compact torus, but does not automatically justify differentiation under that integral. A distributional proof is another option, with its own integration-by-parts obligations.

After pole elimination one also needs a **support-transfer lemma** from the existing `IsConeSeriesMultiple` certificate for P to the Laurent polynomial F=P/D_-^N. This is not literal cancellation of two finite polynomials: the certificate uses an arbitrary formal series, supported in a union of compact-Weyl translates. Division/cancellation in that completion needs an actual proof.

If one obtains support(F) contained in W_K(kappa + rootCone(l)), quadratic spectral rigidity is elementary. For a representative kappa+v with v in the cone, choose the order-reversing test o=-l. Then l dot v >= 0. Equality of Casimir eigenvalues says

    |l+2v|^2 = |l|^2,
    hence 4(l dot v + |v|^2)=0.

Therefore v=0. Weyl antisymmetry and the top coefficient give the desired alternant. The cone condition is indispensable: even equal sum and equal squared norm do not determine a Weyl orbit, as the triples (5,1,0) and (4,3,-1) show.

## The normalization obstruction

Replace dg by c dg for c>0, keeping c_l and the Haar probability on the compact form fixed. Then

    d_l -> d_l/c,
    integral_G c_l(g^-1 x g) dg -> c times that integral,
    Theta = d_l integral_G c_l(g^-1 x g) dg -> Theta.

Every assertion about the normalized character, including its radial equation, its rationality, its support, and its lowest coefficient, is unchanged. The asserted absolute identity

    d_l * compactKTypeNormSq = 1

is not unchanged. It therefore cannot follow from only those character assertions. A statement tying the chosen noncompact measure to the compact normalization is necessary.

In the pinned proof this tie is `orbital_eq_char_sub_offOrbitIntegral` at `OpenOrbitIntegral.lean:387`, followed by the controlled error. The proposed radial route can replace the many-coefficient **identification** stage, but it cannot erase this scalar **calibration** merely by observing that the normalized leading coefficient is 1.

## A plausible restricted calibration, not a completed shortening

Once F is already known to be the alternant, multiply the open-orbit identity by the full Weyl denominator. Both the compact and K-alternants have the same unique lowest exponent along the bounded rank-order ray o_i = number of l_j greater than l_i. Thus only a single leading coefficient is needed to recover the scalar.

One can aim to specialize the existing continuation and error estimate to x=epsilon*t^o and auxiliary shift e=0. This avoids the general low-level coefficient extractor's minimum-support selection, arbitrary e, and character-independence argument. It also avoids multiplying by the extraneous D_-^N when calibrating an already identified F. However it retains:

* the exact open-orbit integral comparison;
* analytic continuation from the accretive torus to the positive ray;
* an off-orbit decay estimate, with enough gap to dominate the Weyl denominator;
* its current minor-growth and compactness inputs, unless separately replaced.

Accordingly this is a contingent second-stage refactor, not a validated deletion of the 600-line analytic file. Its net advantage depends on the cost of the new radial-integral adapter, pole lemma formalization, and support transfer.

## Recommendation

Keep this route as an independently novel research direction with three explicit gates: radial-integral transport, cone-support division, and a genuinely shorter calibrated scalar extraction. Do not present it as a completed significant shortening or as eliminating the need for Haar normalization.

