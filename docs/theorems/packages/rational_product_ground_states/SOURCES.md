# Source audit

Accessed via the GitHub connector on 1 December 2026. The main catalog reports 160 packages and 1169 listed results; it explicitly distinguishes stated proofs from independently checked or formalized proofs. The web README reports coverage of 375 OpenAI result families, Anthropic's five projects, and AxiomMath's seven entries. These are the catalog's reported counts, not an independent recount.

## Direct mathematical dependencies

1. [OpenAI family 004.1, web catalog statement](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/number-theory/004-hilberts-tenth-problem-over-q/004.1-hilberts-tenth-problem-over.md), blob `fb0adc23dce21a40c9ac1868bcf17b119b508915`. Theorem `thm:main` and corollary `thm:degree-normal-form` assert H10(Q) is undecidable and has Turing degree 0'. This is the only imported recent arithmetic premise of the undecidability corollaries. Pinned upstream snapshot: [3344da59991ed94f9ba711217b29c1d760badfa6](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Hilberts-tenth-problem-over-the-rational-numbers-October-6-2026). No Lean build or independent verification of the upstream proof was performed.
2. [ProveIt octic spheres paper](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/octic_spheres_research/paper.tex), blob `b9a121698e074981380cb2a898df0e52c787b905`, arithmetic preprocessing and compact encoding. The local selector `(s^3-s-1)(s^2-s+6)` and the irrational escape point/small rational scale/four-square padding inspire the present construction. The selector and all lifting arguments used are reproved. The smooth octic theorem itself is not used.

## Screening and overlap limitations

* [Catalog README](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/README.md), blob `15f7912a39bacc3e040300a0538689e061ea5d2a`, read in full.
* [RESULTS.md](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/RESULTS.md), blob `e215a8227486dfa652132d277de51e1bb1c66558`, retrieved and searched for rational-product-state, rational-amplitude, rational-product-SAT, and quantum-satisfiability phrases. No matches under those patterns. This is a targeted text scan, not a comprehensive review of 160 papers.
* [Web README](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/README.md), blob `985b403abcdc6749a166aefe6a974b19fb85d911`, read in full; [OpenAI index](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/README.md) screened. [Anthropic AF-E01 statements](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/anthropic/theoretical-computer-science/k-cnf-counting-and-eth/statements.md), blob `5c346ed84c9aad974741786ddb47d6bb79bf68f1`, examined along with the ProveIt quantum energy-density and weighted-counting papers as an alternative direction; they are not assumptions here. AxiomMath was identified through the web index, but its ERH statements are not needed for this proof.
* The index includes a nilpotent representation gap, rational orthogonal rank, rational team games, and smooth rational-point universality, so the choice here is specifically rational quantum product ground states, not another general rational-point or graph-rank construction. No claim is made that every potentially overlapping manuscript was read in full.

## Related literature

A targeted web search for rational product quantum SAT, rational quantum satisfiability, and two-local qudit product satisfiability retrieved:
* A. Montanaro, C. Shao, D. Verdon, [Testing Quantum Satisfiability](https://doi.org/10.1007/s00220-025-05377-4), CMP 406 (2025), 241.
* [An Unholy Trinity: TFNP, Polynomial Systems, and the Quantum Satisfiability Problem](https://doi.org/10.4230/LIPIcs.ITCS.2026.7), ITCS 2026, art. 7, which treats product-SAT and multihomogeneous polynomial equations.

These establish relevant context; they do not certify novelty of the present theorem. The claimed new combination is a fixed finite rational alphabet, seven-dimensional local spaces, planar bipartite degree-three graphs, known real product and rational entangled ground states, local arithmetic solvability, and rational approximate solutions violating at most one edge. No exhaustive literature search or peer review has been performed.
