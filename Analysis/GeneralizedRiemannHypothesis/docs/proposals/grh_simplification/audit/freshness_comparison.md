# Final novelty comparison: direct selfdual neighbour lattices

## Snapshot and conclusion

The final proposal audit is pinned at `5719b1e3620ac993a600a9fcd8ae28e6e6ace986`; the Lean analysis source remains pinned at `065d677592940df3a48762d427d3efa6bd3acdef`. The conservative exclusion union has **56 packages: 15 current and 41 historical-only**. The inventory records each review's own depth separately from claims inherited from earlier inventories. This is a comparative audit of the supplied proposal corpus, not a complete literature-priority search.

The additional candidate is the removal of the **actual neighbour unitary** from the seesaw argument. Define the lattice directly by a residue hyperplane at one selected place, its conjugate-dual over-lattice at the mate, and the existing diagonal data elsewhere. For this lattice M, prove the phase-correct finite Heisenberg fixed-line theorem without first presenting M as gL0. Use an integral section C = i + k c satisfying C(M) contained in L; selfduality then supplies C*L contained in M and the translated zero-term interface.

This mechanism is additional to the inspected proposals. It is close to a newly added proposal, so the distinction and incremental scope must be stated explicitly.

## Closest fresh primary comparison

[Dirichlet_GRH_Weil_simplifications](https://github.com/VladimirReshetnikov/ProveIt/tree/5719b1e3620ac993a600a9fcd8ae28e6e6ace986/Analysis/GeneralizedRiemannHypothesis/docs/proposals/Dirichlet_GRH_Weil_simplifications) was read directly: README, main report, all mathematical/interface sections, the neighbor patch and VacuumCoordinates artifact, plus the finite-column theorem interface. Its section [fixed.tex](https://github.com/VladimirReshetnikov/ProveIt/blob/5719b1e3620ac993a600a9fcd8ae28e6e6ace986/Analysis/GeneralizedRiemannHypothesis/docs/proposals/Dirichlet_GRH_Weil_simplifications/sections/fixed.tex) and [source patch](https://github.com/VladimirReshetnikov/ProveIt/blob/5719b1e3620ac993a600a9fcd8ae28e6e6ace986/Analysis/GeneralizedRiemannHypothesis/docs/proposals/Dirichlet_GRH_Weil_simplifications/ports/neighbour_witness.patch) give the decisive comparison.

| Interface | Fresh existing proposal | Additional no-unitary proposal |
|---|---|---|
| Neighbour lattice | Retains the definition gL0 for supplied g = latticeUnitary | Defines M directly by paired residue conditions |
| Integral lift | Retains B0 = i g + k c on standard L0 | Uses C = i + k c on M |
| Fixed line | Uses covariance by U_g from the standard fixed line | Proves the fixed line for arbitrary integral selfdual M |
| Vacuum identification | Scalar times U_g e, followed by its finite column | Canonical finite lattice sum directly, with the needed scalar and phase |
| Translated argument | Unitary inverse/adjoint and the old g presentation | C* translation obtained from C(M) contained in L and selfduality |
| Constructor scope | Keeps neighbourUnitary, neighbourCoeff, latticeUnitary and their local identities | May retire those actual constructors when all callers have been adapted |

The fresh report already proposes equality in finite Bessel to recover the full finite Weil column, exact support/cocycle coefficients, semilinear Galois transport, and a fixed-line shortcut using the supplied neighbor g. These are excluded. It also already bypasses the arbitrary-splitting existential unitary witness in two consumers and identifies 64 lines of general declarations outside that specialized argument. Those 64 lines cannot be counted as additional savings. The original finite projector/fixed-line backup is therefore insufficient as the final recommendation by itself.

The fresh report does not eliminate g: its proof and patch explicitly instantiate latticeUnitary, invoke the decomposition with g, and identify the vacuum with U_g e. Its general algebraic coordinate artifacts prove finite saturation and determination of a vector on a known line; they do not prove the arbitrary-selfdual-lattice fixed-line theorem or the new integral-section translation interface. The source mechanism of the strengthened proposal is consequently distinct, while much of its elementary representation-theoretic input should be reused.

The same fresh package's real oscillator proposal is independently excluded: differentiated Heisenberg commutation and ladder bounds yield a displacement-tail estimate with symplectic norm exponent 2q. No part of this real estimate belongs to the additional finite recommendation.

## Closest earlier lattice and averaging proposals

[Residue-projector gluing](https://github.com/VladimirReshetnikov/ProveIt/blob/065d677592940df3a48762d427d3efa6bd3acdef/Analysis/GeneralizedRiemannHypothesis/docs/proposals/grh_simplification_proposal_2e2be247/grh_simplification_report/sections/03_gluing.tex) was read in full. It constructs D = P + pi(1-P) and B = pi P + (1-P), handles graph matrices and a square-zero congruence gauge, and **retains** DividedLattice.exists_reducedInverse_eq to supply a unitary realization. Its source target is GluedLattices. The additional proposal changes the NeighbourLattice/AdmissibleEvaluation interface so no such realization is needed there. Residue hyperplane/line duality alone is standard and is not the new claim.

The companion UU* proposal replaces partial-Hecke/dual-hyperplane root chains in LocalGL. The parahoric proposal computes a projective return probability for finite GL stabilizers. Neither supplies the finite Heisenberg lattice/section interface above.

Three nearest historical packages were inspected at primary-text level, with exact Git blobs recorded in proposal_audit.md and novelty_summary.json. `GRH_false_lift_averaging_proposal` uses a vector-valued Reynolds average and point stabilizers to kill bad support in BottomOfTower; `grh_coefficient_contraction` evaluates weighted finite orbit transporters and anchored gauge stabilizers; `orbital_theta_exchange` constructs determinant-twisted GL orbital sections and complementary-frame matching. Their explicit future directions are also excluded. Generic finite averaging or support annihilation must be credited as background, not presented as a new result. None supplies the no-unitary selfdual-lattice/section adapter.

## Other fresh package

[grh_compact_localization](https://github.com/VladimirReshetnikov/ProveIt/tree/5719b1e3620ac993a600a9fcd8ae28e6e6ace986/Analysis/GeneralizedRiemannHypothesis/docs/proposals/grh_compact_localization) was read in full at the primary-report level. It replaces the CoprimeFactors/FibreIntegral cancellation route with a primary-plane projector, polynomial Sylvester lift, compact unipotent average, normalized compact-open orbit tube, and finite covering of constant multiplicity. This full mechanism is excluded. Its GL conjugation and invariant-distribution interface is separate from the Heisenberg selfdual-lattice reduction.

## Limits of this conclusion

The corpus comparison supports a new source-level simplification; it does not verify a completed Lean integration. The arbitrary-lattice theorem must retain the actual lattice splitting of the Heisenberg cocycle, including all places allowed by the source. The integral section must preserve the source's coefficient and away-from-selected-places conditions. Its adjoint must give the precise translated-zero-term statement, rather than equality only up to an uncontrolled phase.

Any net reduction must subtract new lattice and section lemmas from declarations actually retired after all existing proposals, especially the supplied-unitary shortcut, are assumed implemented. The audit does not independently assert a line-saving total.

As a secondary candidate, ordinary torus Fourier reconstruction in MultiplicityOrbitalIntegral also remains unoccupied in this corpus. Its integer-coefficient/Bessel finite-support argument is different from the fresh package's finite orthogonal-column saturation. Its source shortening is separately limited by the cost of proving the needed compact Weyl integration adapter.
