# Exact finite-place isolation and scalar Rallis formulas: novelty audit

Readable source pin: `cb598e155abe988e665222b7865f30f2c10bebef`.

Compact companion files inspected locally:

- `review_core/upstream_compact/grh-compact/src/Lib/SiegelWeil/RallisInner/SharpData.lean`, especially `hasSum_partialIntegral_coset`, `tendsto_partialIntegral`, `exists_integral_isotropic_frame`, and `exists_dual_datum`.
- `review_core/upstream_compact/grh-compact/src/Lib/Weil/CompactLift/RallisFormula.lean:185–269`, especially `integral_eq_zero_of_lift_eq_zero` and `rallis_inner_product_euler`.
- `review_core/upstream_compact/grh-compact/src/New/Exchange/CharacterLiftNorm.lean:195–250`, the finite-product/partial-integral Euler calculation.

## Verdict

**This is additional relative to the inspected proposal corpus.** It replaces the intermediate contract: construct exactly the scalar mixed-coefficient integrals and paired sums the consumers need, without first constructing an injective Rallis operator on all bounded functions. The finite test-vector construction and its use are already present in the compact companion. A report should explicitly credit that source and describe the recommendation as migrating an existing shorter argument into the readable development; it should not claim this is newly invented mathematics.

The conclusion follows from full-text inspection of the 16 current packages, their exact nearby mathematical arguments, and the inherited mechanism inventory. Historical packages reviewed only through the inherited inventory retain that limited reading depth; see `inherited_exclusions.tsv`.

## The exact mechanism

Let `f` be vacuum at a finite set `A`. In the unchanged stable range `M>2n`, the compact theorem constructs one datum `f'_A` satisfying, for every adelic group element `g`,

\[
\langle f'_A,\omega(g)f\rangle
 =\mathbf1_{\{g_f\text{ integral at }A\}}
    \langle f,\omega(g)f\rangle.
\]

The construction uses an integral isotropic frame `x` with selected rows forming the identity, a finite adelic scalar `z` sufficiently large at the finitely many selected places, the unitary unipotent `1+zxx*`, and a Heisenberg translation. A commutation phase detects a nonintegral matrix entry and forces the coefficient to vanish. On the integral subgroup, the vacuum projector calculation recovers the original coefficient with its exact scalar. This is a support statement for the **matrix coefficient as a function of `g`**, not just a support statement for a vector in Heisenberg coordinates.

If `theta_f(y)=0`, pair it with `theta_{f'_A}(y')` and use doubling. The truncated integral of the fixed function

\[
\Phi(g)=\langle f,\omega(g)f\rangle\langle y',R(g)y\rangle
\]

is zero. Let the finite sets `A=R\\S0` exhaust all places outside the ramified set. The sets of group elements integral at `A` decrease to the subgroup integral everywhere outside `S0`. Since doubling already proves `Phi` integrable, dominated convergence applies to the **fixed** integrable function, with bound `|1_A Phi|<=|Phi|`. No uniform estimate for the changing test vectors `f'_A` is needed. Sharpness identifies the limiting integral with a nonzero finite mass times the real matrix-coefficient integral. For an edge vector, the latter is a known nonzero scalar times the Petersson pairing, so the vanishing lift forces `y=0`.

## Why the whole operator layer may be bypassed

The compact `hasSum_partialIntegral_coset` assumes integrability of the actual coefficient product. Disjoint-coset integration then yields the required `HasSum` statement directly. In particular, set `B=empty`, `A=D=S0^c`, and use `cosetRep`. Sharpness evaluates each partial integral as the desired real coefficient pairing. This proves the exact scalar norm formula without an independent theorem that the bare vacuum weights are absolutely summable.

The readable source already has `New.Data.exists_heckeAlgebra_eq_mul_inner_of_hasSum_rallisTerm` at `New/Spanning/Multiplicities/EqualMultiplicities.lean:139`. It consumes paired sums directly. The wrappers through `rallisOperator`, `rallisOnGood`, and their universal series properties are therefore not logically forced by that consumer. The core-architecture audit has checked the compact determinant-chain route and identified this existing adapter as the migration target.

The rank-one Hecke-value client is a distinct dependency to migrate. The compact `CharacterLiftNorm` calculates finite products of local factors and partial integrals, then passes to the known analytic Euler product. This avoids reinstating the general `vacuumSum` layer just for that client.

## Exact comparison with existing proposals

| Existing mechanism | What it explicitly retains | Additional step here |
|---|---|---|
| `rallis-intersection-count/report.tex:149–179`: count lattices by intersection, obtain local nonidentity mass below one half | The bounded-function contraction `R_B=1+E_B`, finite-exception blocks, disjoint-block composition, and `eq_zero_of_rallisSeries_eq_zero` | Eliminate this operator-injectivity contract using exact finite-place test vectors and exhaustion |
| `grh_simplification_42fef19f/.../report.tex:437–474`: double sublattice zeta bound in the easier stable range | Near-identity norm bound, finite-tail induction, operator factorization, integration, level, form-production, Euler-product APIs | Use actual matrix-coefficient integrability and direct scalar sums; no rank redesign is required |
| `grh_simplification/grh_simplification.tex`: direct selfdual neighbor lattice plus integral section and compact vacuum-line averaging | Upper-bound translated zero-term map, its phase and lattice constraints; the supporting finite compression identity concerns projectors | Construct a mixed coefficient with exact integral-group support and use it in the lower-bound nonvanishing argument |
| Historical `Dirichlet_GRH_Weil_simplifications` | Finite Bessel equality recovers a vacuum column, Heisenberg phases, semilinear transport, and a translated zero-term interface | The novelty is the downstream finite-place isolation/exhaustion argument, not finite character orthogonality or the vacuum-column computation |
| Historical `orbital_theta_exchange` | Primitive-frame orbital projection and finite twisted-coinvariant certificates for determinant exchange; it retains analytic coefficient vanishing | A different analytic client: avoid the general unramified Rallis operator altogether |
| Finite-Hecke symmetrizer / `UU*` Gram-chain proposal (`02b_chain.tex`) | Local Iwahori/parahoric operators and root-chain recurrence in `SphericalChainLemma` | Direct paired theta-norm sums and their already-existing spherical-Hecke adapter are a different chain and consumer |

The comparison is semantic rather than a keyword argument. The two Rallis proposals expressly say that the near-identity contraction remains, and give the resulting stronger operator theorem. The compact strategy makes that theorem unnecessary for the production route.

## Avoiding double-counted savings

At the readable pin, the three original modules have 2,030 physical lines:

| Module | Physical lines |
|---|---:|
| `Lib/SiegelWeil/NeighbourLattices.lean` | 696 |
| `Lib/SiegelWeil/UnramifiedSeries/VacuumCoefficients.lean` | 664 |
| `Lib/SiegelWeil/UnramifiedSeries/RallisSeries.lean` | 670 |

The intersection-count report's headline target is 1,019 original lines, and the double-zeta report's headline is 1,022. For the user's requested incremental comparison, use the **larger conservative union of every touched region** in `rallis-intersection-count/audit/regions.tsv`, including adaptation-only regions, and the slightly broader double-zeta endpoints. The core-architecture audit computes this union as follows:

| Original module | Earlier touched regions, inclusive | Conservative prior total |
|---|---|---:|
| `NeighbourLattices` | 1–696 | 696 |
| `VacuumCoefficients` | 211–280; 377–405; 407–662 | 355 |
| `RallisSeries` | 75–126; 130–140; 394–461; 474–503 | 161 |
| **Union** | | **1,212** |

Respect the assumption that these proposals may already be implemented. After excluding that entire union, **818 original physical lines lie outside the earlier touched regions**: 509 in `RallisSeries` and 309 in `VacuumCoefficients`. Some helper definitions/lemmas must remain or be relocated, and the direct finite-cutoff, exhaustion, scalar-coset and consumer adapters must be charged against the result. This 818-line figure is therefore an incremental **gross candidate region**, not a claimed net reduction.

The full 2,030 lines are a useful current dependency envelope, not an additional net saving. A fair claim is that this proposal can retire the majorant obligation itself (including whichever earlier replacement implements it), plus a substantial operator/convergence layer the earlier proposals explicitly retain. Final net counts require a readable-source port and build.

## Boundaries to state clearly

- Retain the doubling inner-product formula and its actual-integrand integrability proof.
- Retain the exact finite vacuum coefficients, Haar normalizations, finite level mass and real edge nonvanishing constants.
- Retain the stable range `M>2n`; the compact finite frame needs `2n<=M`, and doubling needs strict inequality.
- Do not claim that an arbitrary complex convolution kernel is positive or that nonvanishing is automatic from the identity term.
- Do not claim a Lean replay of the readable migration unless performed. The compact source provides a concrete proof template and feasibility evidence; that differs from a verified integrated replacement at the readable pin.
- Avoid describing this as only a shorter proof of global Rallis operator injectivity. It bypasses that stronger theorem; the new interface is the actual theta-lift and paired scalar norm formula.
