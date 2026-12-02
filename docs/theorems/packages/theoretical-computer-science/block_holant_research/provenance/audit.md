# Dependency, correctness and novelty audit

## Nonclassical premise

The new proof calls the *bipartite* arbitrary-integer-table version of the theorem `Precision-robust Boolean contraction` in the local `interaction_cycle_rank_simulation` package. This matters: using only bounded-degree contraction would not directly justify the final logarithmic-arity lookup tensor, and using only unweighted #CNF would not justify arbitrary signed high-precision weights. The package's precision-robust theorem explicitly extends to the original source-degree bound. The OpenAI quantitative appendix and the precision-lifting argument are accepted, not independently reconstructed. Anthropic AF-E01/02 was read but is not needed for this proof. The AxiomMath ERH and matrix multiplication results are not dependencies.

## Proof obligations addressed

- **Weights and ranks:** clear rational denominators once; split nonzero rank-one integer matrices by a nonzero pivot. Save the pivot product globally. No numerical rank approximations. Rank-zero matrices give zero.
- **Block separation:** messages exclude the shared parent vertex's factor; the parent inserts it exactly once after histogram convolution. Child tables are computed once, not recursively recomputed for every histogram. The number of histogram coordinates is fixed.
- **Cyclic kernel:** for a nonsingleton block minimum degree is two; rank one cycles are contracted directly; for rank at least two the total surviving degree is at most `6(beta-1)`. Degree-two path contraction preserves each endpoint's type. Loops after suppression have two different ports.
- **Wire count:** balanced adders use a sum of `O(d i / 2^i)` wires; the arbitrary lookup is one factor of logarithmic arity, not a circuit of polynomially many lookup gates. Encoding rejects invalid bit strings, every valid label assignment has one completion, and bipartization is by equality subdivision.
- **Backend:** the compiled Boolean network has `Theta(beta)` wires for beta>=2, and `O(log(beta+2))` maximum degree. Thus the source-degree condition holds for all sufficiently large beta; the bounded exceptional range is enumerable.
- **Bit length:** every structural message is a sum of products of disjoint original factors (the original rank-one edges have been split into two factors). The number of original label assignments and product of integer magnitude bounds have polynomial logarithm. Intermediate table size, number of block queries, and stored messages remain polynomial in the full binary input length for fixed q,t. The proof does not rely on unit-cost large integer arithmetic.
- **Statistics and sampling:** arbitrary edgewise statistic weights can increase matrix rank, so the profile theorem explicitly uses a potentially larger b'. Conditioning by row/column masking cannot increase rank, and a subgraph's blocks are contained in original blocks. Exact sampling uses rejection, hence expected rather than worst-case bit time.

## Comparison and limitations

The main catalog and web catalog indexes were inspected. Relevant local reports on cycle-rank simulation, degree-constrained forests, incidence-mass counting, and connectivity gates were compared. The previous cycle-rank theorem is for bounded-degree constant-bond networks and measures total cycle rank; the present theorem handles arbitrary degree via a polynomially described typed-histogram model and localizes the cost to the maximum block cycle rank after rank-one absorption. The signed directed-forest and connectivity results address different nonlocal predicates. Earlier external adder gadgets are acknowledged; none of the classical ingredients is claimed as individually new. The contribution is the combined parameterized exact bound using the accepted new contraction result. The search was targeted rather than exhaustive; global novelty and a named open-problem breakthrough have not been established.

No matching lower bound is proved. There may be better algorithms on particular families, e.g. graphs of bounded treewidth. General global connectedness, growing alphabets/types, unrestricted binary-encoded capacities, and arbitrary nonsymmetric high-degree tensors are outside the stated scope. A polynomial-time regime is an upper bound, not a sharp complexity phase transition.

## Validation

`code/verify.py` compares exact rational reductions with exhaustive enumeration on small graph instances and checks larger examples against separate closed formulas. It tests the spin-configuration encoding and balanced adders independently. It does not implement the fast upstream tensor contraction theorem, and is not a benchmark of the claimed asymptotic time. The paper was compiled with pdfLaTeX and all 12 rendered pages inspected in a contact sheet. No new Lean proof, external peer review, or repository write was performed.
