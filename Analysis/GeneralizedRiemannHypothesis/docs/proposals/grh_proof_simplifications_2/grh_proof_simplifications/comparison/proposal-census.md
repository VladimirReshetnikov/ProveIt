# What the earlier proposals change

The primary comparison is the twelve directories at commit `42fef19fc350f962f2764d4f969997453437fe61`. The table identifies the topics that most help distinguish their changes from direct ideal summation and primitive-function degree counting. A source identifier search is reproducible in checks/audit_scope.py. The assessment of overlap uses the mathematical content as well. [Pinned proposals](https://github.com/VladimirReshetnikov/ProveIt/tree/42fef19fc350f962f2764d4f969997453437fe61/Analysis/GeneralizedRiemannHypothesis/docs/proposals)

| Directory | Earlier subject |
|---|---|
| grh-tuple-packing-and-minors | Count sublattices by generators. Control a principal minor through matrix words. |
| grh-two-simplifications | Finite Fourier and basis counts for a local character sum, together with a definite genus count. |
| grh_adaptive_far_cutoff | Choose a favorable remote cutoff in the signed Laplace argument. |
| grh_adelic_minima_and_cm_periods | Count translated lattice points using adelic minima and bound a CM period using a Gaussian row sum. |
| grh_cup_transgression_review | Replace part of a cohomology calculation by an explicit cup-homotopy identity and Frobenius descent. |
| grh_finite_jet | Select the analytic remote cutoff using finitely many Laplace samples and a Taylor polynomial. |
| grh_flag_density_simplification | Factor a local frame measure through a flag and quotient determinants. |
| grh_rows_and_couplings | Count primitive residue rows, use a fixed-span coupling for the relevant corank estimate, and obtain a coefficient witness. |
| grh_simplification | Construct a neighbour lattice and integral section directly in the finite Heisenberg argument. |
| grh_simplification_proposal_2e2be247 | Use a Gram identity, a finite Hecke reconstruction certificate, and a residue projector for glued lattices. |
| shorter-theta-lift-proof | Short character sums, the quadratic large sieve, spanning ramified forms, and prime-number-theorem steps. |
| signed_theta_gain_simplification | Strengthen a local colength bound and combine signed local gains in a determinant argument. |

The first new estimate sums positive integrals on subsets of a local group. At a finite place its index is the denominator ideal of a group position. The height weight pays for changing the gauge inside the second-moment estimate. This distinguishes it from both the finite character sums and the contributions of lattice frames with different link subspaces. The historical comparisons in shell_review.md cover three especially nearby arguments, including precedents for applying zeta estimates directly in other parts of the proof.

The second proposal works on a different object, the local coordinate algebra of the torsion group in the Shimura deformation argument. It uses two-variable additivity and residue-field equivariance to read off the first surviving degree. Neither a Taylor expansion of an analytic Laplace transform nor group-cohomology Frobenius descent provides that dimension count.

## Later snapshot

From the study revision to `6a67b12661e9ba9f9310381ded321e74752462f4`, the proposal directories grh-two-simplifications, shorter-theta-lift-proof, grh_adaptive_far_cutoff and grh_finite_jet were removed. There were no added or modified proposal texts in that comparison. Changes to the analytic reduction and the unfolded moments occurred elsewhere. The shell, one-frame, gain, tangent-count and tangent-bound files compared here had identical blobs at the two revisions. The report and patch use the original snapshot for all line references and measurements. [Later revision](https://github.com/VladimirReshetnikov/ProveIt/commit/6a67b12661e9ba9f9310381ded321e74752462f4)
