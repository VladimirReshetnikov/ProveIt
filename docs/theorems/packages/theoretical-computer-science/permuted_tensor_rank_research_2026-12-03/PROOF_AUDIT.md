# Proof audit

The new implications were checked by their author and by a finite exact checker, not by an independent referee or a proof assistant.

| Issue | Resolution |
|---|---|
| Rank of each predetermined tensor | All designated triangles admit one proper 3-coloring; grouping colors gives square matrix multiplication with side `2^Q`; the product of triangle decompositions gives the matching upper bound. |
| Isomorphic factors | Uniform padding to local dimension 256 makes arbitrary leg permutations well typed. Local injections and their left inverses preserve rank in both directions. |
| Partywise versus external tensor product | The graph overlay describes the partywise product. Only the two resulting *identical disjoint copies* are shown to have additive log-rank; this follows by merging their corresponding parties for the lower bound. No general multiplicativity assumption is used. |
| Template independence | Both halves are fixed once n is known. The left side has a fixed supply of triangles, the right side n identical cyclic equality blocks and fixed reserve slots. Every actual edge uses one unused port at each endpoint. Unused matching edges are routed to dummy slots. |
| Simplicity on reduction images | No matching edge can duplicate an equality-gadget edge; ports, gadget vertices and reserves are disjoint categories. Triangle expansion adds distinct private vertices. Arbitrary input permutations need not produce a simple overlay; integer triangle multiplicities in I2 handle that case for NP membership. |
| Cyclic rounding | One unequal adjacency is impossible; two breaks allow at most eight changes; three or more breaks allow at most eleven changes. Thus plurality rounding changes at most four ports per break. Each port has at most one actual matching edge. |
| Gap denominator | `delta(J) >= delta(G)/4`; `Q <= 187 m` after removing isolated vertices; `delta(G) >= m/16100` on no instances. Together with I2 this gives `L/(2Q) >= 1/(1600*4*16100*187)`. |
| Exact decision vs gap | Every valid permutation overlays 2Q designated triangles. By I2 equality is equivalent to a proper 3-coloring. Hence a finite NP witness exists even when there is no promise on the defect. |
| Flattening rank | On reduction images the product is a disjoint double of a triangle expansion, whose base/private cut saturates two edges per triangle. This is a statement about the maximum only. |
| Effective vs ambient dimension | Original template max graph degree eight, padded local dimension 256. Reduction overlay max graph degree ten, effective dimension 1024. Actual padded product local spaces have dimension 65536. |
| Input size | Explicit permutation of O(n) legs and O(n)-size fixed graph template. No lower bound is claimed in the exponential dense tensor encoding. |

The full test log verifies 81 equality gadget colorings, 4,111 feasible 17-cycle DP states (sharp rounding factor four), 1,000 parameter bounds, 60 full-size construction examples, 1,200 randomized full-size port assignments (fixed seed), and exhaustive 688,905 port assignments on nine small 3-port instances. The last tests are small analogues, not exhaustive tests of the 17-port constructions. The verified exact example graph deficits are zero for C4 and one for K4. The reported rank-defect intervals are derived from the accepted theorem, not measured.

The weakest link in independent mathematical certainty is the imported quantitative triangle-system result; it is accepted here precisely as stipulated, and is not reverified. The bounded-degree coloring-gap construction is also imported. The research result is a conditional reduction and decision theorem, not an unconditional resolution of a long-standing conjecture, and the gap constant is deliberately conservative.
