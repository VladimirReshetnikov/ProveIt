# Novelty and prior-work audit

Date: 1 December 2026. Scope: the specified ProveIt snapshot, its web catalog, and targeted public primary-source searches. This is not a global priority certification.

## Contribution being assessed

For `A = S + UV^T`, exact rational Hamiltonian-cycle sums admit the accepted-input bound

`poly(L) * 2^{O(beta/sqrt(log(beta+2)))} * binom(n+r,r)^{O(1)}`,

where `beta` is the feedback edge number of the **simple undirected off-diagonal support of S**. An unconditional kernel-enumeration algorithm gives

`poly(L) * 2^{O(beta)} * binom(n+r,r)^{O(1)}`.

The new part is the sign-preserving routing compression that changes the sparse parameter without losing the rank term. Edge derivatives and path sums are elementary consequences and are not separate priority claims.

## Direct comparison with the source collection

| Source | Existing statement | Difference in this package |
|---|---|---|
| `sparse_lowrank_hamiltonian/main.tex` | Sparse-support-size exponent `f(m)` and the same binomial rank factor | Replaces `m` by simple-support feedback edge number `beta`; resolves that paper's explicit Research Question (1) |
| `sparse_lowrank_exact_research/main.tex` | Related cycle-rank dependence for permanent/hafnian | Adds the one-cycle connectivity filter, whose signs survive compression through boundary routings |
| `interaction_cycle_rank_simulation/paper.tex` | Ordinary bounded-degree tensor contraction in interaction cycle rank | The present network contains global blue-cycle signs and unbounded-degree core vertices; those require additional routing/sign and capacity arguments |
| `degree_constrained_forests/forest.tex` | Signed determinant-based forest counting in a graph-size/degree parameter | Different object and parameter: dense low-rank Hamiltonian sums with few feedback edges only in the correction |
| `web/anthropic/.../k-cnf-counting-and-eth/statements.md` | Uniform exact bounded-width model counting | The proof imports the stronger internal clique interface explicitly stated in the source Hamiltonian package, rather than inferring arbitrary tensor contraction from a fast SAT statement |

The full package index and statement catalog were searched; the proof of every unrelated package was not independently reviewed. The `web` catalog was examined as required, including its algorithmic indexes and relevant detailed entries.

Pinned source:

https://github.com/VladimirReshetnikov/ProveIt/blob/fb9efe1678db6a9ceede3563b54f7865100fa959/docs/theorems/packages/sparse_lowrank_hamiltonian/main.tex

## Public primary literature checked

1. Vaibhav Tulsyan, *Counting Hamiltonian cycles in sparse graphs in subexponential time, assuming the new #SAT algorithms*, 31 October 2026. https://hexagonmath.org/2610.00672v1
2. Baitian Li, *Counting Perfect Matchings and Hamiltonian Cycles Faster*, ICALP 2026. https://doi.org/10.4230/LIPIcs.ICALP.2026.138
3. Hans L. Bodlaender, Marek Cygan, Stefan Kratsch, Jesper Nederlof, *Solving weighted and counting variants of connectivity problems parameterized by treewidth deterministically in single exponential time*. https://arxiv.org/abs/1211.1505
4. Radu Curticapean, Nathan Lindzey, Jesper Nederlof, *A Tight Lower Bound for Counting Hamiltonian Cycles via Matrix Rank*. https://arxiv.org/abs/1709.02311

These provide context for sparse counting, exact general counting, and determinant/rank methods for connectivity. The width of the entire dense matrix support need not be small when the correction support has small feedback edge number. The present theorem is not an algorithm for arbitrary dense matrices, and it does not supersede general exact-counting algorithms on that whole class.

## Search terms

Targeted searches included:

- Hamiltonian cycle counting low rank matrix feedback edge number sparse low rank
- "Hamiltonian" "cycle rank" "low rank"
- "counting Hamiltonian cycles" "feedback edge"
- Hamiltonian cycles "low-rank" "sparse" complexity
- Hamiltonian cycle counting complement graph feedback edge number polynomial forest

The combined bound was not found in the inspected material. An isolated special case, such as complements of forests or rank-one path corrections, is not claimed to be historically new. The strongest documented novelty claim is the general uniform theorem and the explicit resolution of the source paper's stated extension question.
