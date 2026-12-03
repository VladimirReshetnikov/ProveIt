# Proof review and scope ledger

This is an author-side check of the mathematical argument, not independent refereeing.

| Component | Check / dependence |
|---|---|
| Sparse/dense expansion | Every permutation contributes once for each choice of which entries come from S and which from the low-rank term. Sparse partial permutations decompose into paths and cycles. |
| Transition completion | The path transfer matrix accounts for starting and ending rank colors; the formal exponential of traces counts colored closed walks. Multiplying by type factorials turns unlabeled multisets into labeled path permutations. |
| Local tensor encoding | Loops and reciprocal arcs are explicit special cases; open paths carry a propagated rank color; closed long cycles require separate fugacity correction. |
| Marked cycle sets | Disjoint long cycles correspond to simple even subgraphs with degrees zero or two; chord bits determine all tree-edge bits uniquely. Correct orientations are summed locally. |
| Block localization | Every long simple cycle lies within one block. Boundary messages preserve a vertex color and its in/out capacity, preventing illegal joins at articulations. Sums over marks are taken inside each block message, not over the full graph. |
| Cubic contraction | Capacity and color constraints permit degree splitting, peeling and degree-two contraction. The residual number of wires is O(b_B). Unconditional enumeration is sufficient for the first bound; the faster contraction uses the explicit accepted premise. |
| Interpolation and bit costs | Degree bounds, denominator clearing, rational interpolation, and modular reconstruction are specified in the manuscript. The polynomial factors are not unit-cost arithmetic estimates. |
| Integer fugacity | A separate cycle coloring method handles fixed q without counting marked sets; rank colors are represented by variables, not by additional edge palette states. |
| Small packing | Palette interpolation is local to connected components and uses a supplied valid bound. It does not presume an efficient algorithm for optimal cycle packing. |
| Numerical checks | 772 exact comparisons plus the illustrative example passed. The reference uses exhaustive small-instance routines and is not an implementation or benchmark of the asymptotic backend. |

**Not established:** global priority, matching lower bounds, general subexponential full-profile computation on unrestricted blocks, optimal decomposition discovery, polynomial workspace for the imported solver, or a new machine-checked proof. The decomposition is supplied. The assumptions of each result are explicit. No repository edits were made.
