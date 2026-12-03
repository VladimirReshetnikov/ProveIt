# Sources and scope

Consulted on December 2, 2026, using GitHub repository directory and text-file reads.
The main branch was changing during inspection, so the following are per-file blob identifiers rather than a claim that all reads used one pinned commit.

## Imported premise

- [Web catalog, OpenAI family 379.3](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/379.3-circuit-lower-bounds-for-hamiltonian.md), blob `a96dc83692307ec16a3f01b75e42f55440d3d06b`. Theorem `thm:main` and Corollary `cor:sparse-support`: for every sufficiently large n, there is a bipartite graph with n vertices per side and maximum degree three whose degree-n edge-variable permanent has degree-component border size at least exp(c(log n)^2/(log log n)^2), over the reals. The paper treats this as true at the user's request. No independent check of the imported proof is claimed.
- The catalog gives the upstream source at commit `3344da59991ed94f9ba711217b29c1d760badfa6`, [theorem](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/build/intro.tex#L22-L32) and [sparse-support corollary](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/build/comparison.tex#L298-L307). Upstream links are recorded from the catalog; the source theorem statements were read in the catalog itself.

## Result strengthened

- [Rank-two annealed determinant package](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/packages/theoretical-computer-science/rank_two_annealed_determinant), README and `paper.tex`, latter blob `ffe7dd85a146957c71eee3849f6c72aa44a33bac`. Read the model, rank-one lemma, rank-two matching identity, circuit reductions, approximation and one-query bit reduction. The earlier paper uses fully independent rank-two fixed directions (and also random rank-one realized directions). Our rank-one directions are fixed even as the distribution parameter changes. We use limited independence, so the earlier full-independence threshold is not contradicted. The earlier matching identity and rational truncation/deletion methods are credited; parity-block lifting, input-independent low-order laws and the constant-bias radix reduction are the new deductions presented here.

## Survey paths

- [Main README](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/README.md), category/package index. The initial directory listing reported blob `b43307411e817128f5c7392ef6c8108268ddf312`; a later direct read reported `ebc6898025d9c5460a606c5aac0a3a775f322c18`. The later title-level screen for limited independence, k-wise independence, parity blocks and expected determinants returned the rank-two package. This is not an exhaustive content-level novelty check.
- [Web README](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/README.md), directory listing blob `7c6887e3d6f9ab18c41c51a935a7d66ac425dd01`; [OpenAI CS index](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/README.md); [family 379 README](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/README.md), blob `92b6cf9ab0e5bd915d630024d9efd9ea71a1`.
- [Anthropic fine-grained algorithms statements](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/anthropic/theoretical-computer-science/fine-grained-algorithms/statements.md) and [AxiomMath index](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/axiommath/README.md) were read during candidate selection; neither is used in the proofs.
- Nearby or alternative packages screened at README level: `rank_error_verification`, `stochastic_matching_research`, `binary_kernel_complexity`, `regular_graph_sdp_threshold` in `docs/theorems/packages/theoretical-computer-science`.
- A public literature search on limited independence and expected products found P. Gopalan and A. Yehudayoff, *Concentration for Limited Independence via Inequalities for the Elementary Symmetric Polynomials*, Theory of Computing 16(17), 2020, [DOI](https://doi.org/10.4086/toc.2020.v016a017), for context. No theorem from that paper is needed in our derivations.
- The unconditional bit reduction uses the classical #P-completeness of the binary permanent: L. G. Valiant, *The complexity of computing the permanent*, Theoretical Computer Science 8(2), 189–201 (1979).

## Limits

The new proof is a human-readable mathematical derivation. Worldwide novelty is not certified, the complete catalog was not read line by line, and no independent Lean verification is claimed. The proof is in the exact nonuniform arithmetic model for the circuit result, and in the standard rational bit model for the separate #P-hardness reduction. No GitHub files were modified.
