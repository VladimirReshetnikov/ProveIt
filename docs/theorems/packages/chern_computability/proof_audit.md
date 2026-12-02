# Proof audit and novelty boundaries

## Dependency chain

1. Accept family 242 (single-fold representation of every c.e. relation). It is the only nonstandard imported theorem needed for the realization.
2. The change-event relation is c.e. by sequential simulation and dovetailing; a stable approximation has a finite initial interval of events with alternating bits.
3. The nonnegative straight-line gate compiler preserves complete-witness uniqueness and reduces to quartic integer sum of squares. Invalid tuples have residual at least one.
4. In an invalid block the factor `(5+4j+|z|_1)Q-4j` is at least `5+|z|_1`. The bounded spin term cannot lower this below `2+|z|_1`. A valid block has two energies `-4j ± ||d_b||`; successive valid lower levels are separated by at least two in the needed ordering. The latest event wins. The auxiliary number operator makes the gap exactly one, including in rectangular finite cutoffs.
5. The exact north-pole count of the normalized two-band map proves the lower-band Chern number +1 in the stated convention. The other sector is constant. There is no numerical assumption here.
6. Finite valid base blocks plus coercivity of the invalid and baseline blocks imply compact resolvent and a finite heat trace. Finite occupation blocks and unit norm bounds yield strongly computable dynamics and resolvent.
7. For the converse the common Lipschitz bound and the isolated unique ground state make the winning block locally constant. A finite block's simple lowest band can be certified via a grid and Lipschitz estimates; its Chern number is computable by certified quadrature. Dovetail over blocks. At a fixed parameter accept a certified candidate only when its approximate energy improves by more than half the supplied gap. The winning block is eventually accepted and never replaced. Every input has finitely many improvements because it is bounded below, and supplied lower bounds give computable bounds on their number. No effective lower bound is needed for limit computability.
8. A narrow energy interval separates the winner from every other block; a guiding state with known positive overlap gives a finite list of candidate blocks. Small perturbations preserve the line-bundle isomorphism class by a gapped homotopy.

## Checks performed

- The PDF was compiled in three passes without final LaTeX warnings and rendered all 10 pages for visual inspection.
- Exact checks on a quintic input gave a quartic residual sum, with 216 canonical gate assignments.
- 10,368 occupation/sector checks tested the toy residual and invalid-level inequalities; 15 valid tuples and 10 cross-block comparison cases were checked.
- Exact Pauli commutators, the norm polynomial identity, and the unique positive north-pole preimage were checked; a 300 x 300 numerical integral returned 0.9999999999999999.
- Finite-cutoff examples were checked for change counts from 0 to 8.

These are implementation checks and a mathematical self-review, not an independent proof-assistant check. The universal polynomial is existential, the supplied toy relation is decidable, and the numerical integral is only a sanity check.

## Novelty audit

Inspected both catalog directories, read the family 242 statement and three nearby thermodynamic package descriptions, and screened the extracted RESULTS.md for Chern-number/topological-phase/mind-change/Ershov keywords. This is a targeted screen, not a proof-by-proof reading of all 1,169 package statements or 2,899 selected OpenAI environments. The closest package precedents encode c.e. information in Gibbs traces. The closest web literature located concerns undecidable spectral gaps and Chern-number algorithms given reference ground states. The standard two-band model and single-fold coding are not new here. The proposed extension is the exact hierarchy and the fixed-degree, exact-gap realization of it, with a converse and energy-certificate boundary. No claim of global novelty, accepted breakthrough status, or priority is made.
