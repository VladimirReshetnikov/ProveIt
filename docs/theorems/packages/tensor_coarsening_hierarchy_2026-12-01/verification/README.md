# Verification record

The mathematical proofs are in `../paper.tex` and `../paper.pdf`. The finite verification program checks the concrete combinatorial constructions and scalar estimates used by those proofs. It does not establish a theorem for all dimensions, verify the imported spectral theorem, or certify novelty.

## Recorded run

Command: `python3 code/verify.py`, from the archive root.

Result: **PASS**. Environment: Python 3.12.16, standard library only. Seed: `20261201`. Floating-point tolerance: `2e-12`. The complete machine-readable record is `summary.json`; the concise console record is `run.txt`.

| Check | Recorded count | What is checked |
| --- | ---: | --- |
| All set partitions of an eight-vertex cube | 4,140 | Full group-pair table, including internal edges, and a within-group factor permutation |
| Those partitions with at most four groups | 2,795 | Explicit coverage of the first extension beyond tripartite groupings |
| Binary tensor coefficients | 1,059,840 | All 256 coefficients for each of the 4,140 grouped source-block isomorphisms |
| Integer assignment instances | 17,092 | Exact primal-dual optimality certificates for minimum squared-distance assignments |
| Independently brute-forced assignment optima | 35 | Direct comparison against all permutations on small assignment instances |
| Additional random colorings | 320 | Reproducible sampling on several other finite grids |
| Total local isomorphism certificates | 4,475 | Endpoint bijection, preservation of colors, and exact source-to-target edge mapping |
| Routing grid instances | 15 | Alternating reversals, valid routing matchings, and distinct wire-copy allocation |
| Routed target paths | 622 | Correct antipodal endpoints and at most two path uses of any wire at a stage |
| Binary routing labelings | 50 | Direct checks of the label constraints in selected finite routing instances |
| Sign-partition extremizers | 15 | Exact half-grid shift and attainment of the lower matching-length bound |
| Finite-alphabet scalar libraries | 3,600 | Pointwise and sum-of-prices inequalities for the coherent-source converse |
| Libraries satisfying the scalar premise | 1,900 | The stated necessary length bound whenever the scalar premise holds |
| Optimized parameter cases | 70 | Constants, even grid resolution, routing cost, and direct-sum tag budget |

## Exact checks and numerical checks

Grid coordinates are represented by integer index tuples. Assignment costs are the integer `k^2` times the squared Euclidean distance. Every assignment call checks integer dual feasibility, complementary slackness, and equality of the primal and dual objectives; these checks certify optimality independently of the assignment algorithm's control flow.

Incidence tables, matchings, factor permutations, coefficient identities, antipodal routing, and wire-copy identifiers use exact finite arithmetic. The exhaustive coefficient identities are valid over every field because the coefficients and permutation identities are integral.

Square roots, logarithms, entropy estimates, and scalar spectral-price comparisons are evaluated using ordinary floating-point arithmetic. The smallest recorded negative slack is approximately `-8.9e-16`, well within the stated tolerance. These numerical checks are useful for finding implementation mistakes; the general inequalities are proved symbolically in the manuscript.

For the finite-alphabet converse, satisfying a scalar spectral inequality is treated only as the premise of a necessary scalar implication. The program does not infer actual tensor convertibility from passing that scalar test.

## Routing details covered

The alternating adjacent-swap construction uses two source copies per stage to resolve edge congestion. At fixed vertices of the second involution, added completion edges make a perfect matching but are not used by stationary trajectories. Unused wires are fixed to one label. The implementation tracks distinct factors during repeated visits, so no unused closed wire loop contributes a characteristic-dependent scalar.

## Proof and review status

The transport inequality, entropy aggregation, growing-parameter estimates, and catalyst cancellation are proved in the paper. Independent reasoning reviews checked the new arguments and the consistency of the implementation. This is mathematical review by AI assistants, not external peer review or machine-checked formal verification.

The final PDF was compiled with resolved cross-references, checked for overflowing boxes, rendered on all pages, and visually inspected. `pdf_review.json` records that deliverable check. The small illustration and its JSON certificate are separate from the asymptotic test families.

Running the verifier again overwrites `summary.json` and `run.txt`, so their hashes will change if runtime metadata differs. Check `MANIFEST.sha256` before regeneration if you want to verify the original delivered archive.
