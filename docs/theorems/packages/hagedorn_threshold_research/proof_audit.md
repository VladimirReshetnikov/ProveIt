# Proof audit and boundaries

The mathematical argument was reviewed in this session for the following potential failure modes. This is not an independent referee report or formal proof-assistant verification.

| Check | Reason the argument works |
|---|---|
| Complete witness count, not just primary variables | The imported theorem is single-fold for the entire witness tuple; all arithmetic gates and accumulators are deterministic. |
| Invalid occupations could inflate the density of states | For nonzero integer residual sum Q, `h >= j+1+L`. Thus invalid states have computably bounded occupation for each energy and polynomial counts. |
| Baseline and ground state | Selector zero forces all other occupations except j to zero; the accepted relation has no active witnesses for j=0,1. Invalid states have L>=1, hence energy >=2. |
| Degree and locality | Every residual has joint degree at most two and uses at most three occupation variables. Terms r^2 and y_i r^2 are nonnegative and involve at most four. |
| Uniform effectivity | Program streams are only simulated for n steps when defining d(e,n), so every d is total even for invalid program indices. Counts give a terminating search for all finite-energy occupation labels. |
| Critical-cut upper bound | Multiplicities are lower semicomputable even without the stronger effective compactness property. Strict upper cut is existential-universal over exact finite-box integer comparisons. |
| False high guesses across infinitely many thresholds | The synchronized event E(j,k) tests all earlier lower thresholds. A single fixed failed smaller threshold eliminates all sufficiently late high records; only finitely many pairs remain. |
| Slow left-c.e. approximation at the divergent endpoint | Upward rounding to each fixed grid yields finitely many changes and one final record at least a. Each fixed grid has finite pollution, and errors vanish as the grid refines. |
| Endpoint obstruction | A finite endpoint trace bounds each term; subtracting log(C)/n gives a uniformly lower semicomputable sequence with supremum exactly a. |
| Exact 0'' degree | Separated base-four digits give a positive comparison gap for the decoding. The upper cut is enumerable in 0'. |
| Completeness uniformity | Stream code is computed from the input to a recursive normal-form predicate. The same single-fold polynomial represents the universal decidable relation for all streams. |
| Bounded perturbations | Min-max comparison uses all eigenvalues with multiplicities, not a commutation assumption; positivity of original H and boundedness of B suffice for lower-boundedness. |
| Regularization | Positive occupation confinement is unbounded as an operator, not covered by bounded perturbation invariance. The geometric box tail is effective. |

The source theorem is an accepted mathematical input and not independently verified. Universal coefficients and numerical dimension are existential. Finite tests verify algebraic identities, local support, counts and illustrative stream rules. No new formalization is included. Novelty is relative to the consulted materials; historical priority remains open.
