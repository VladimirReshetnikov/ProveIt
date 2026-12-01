# Source provenance

The four requested repositories were surveyed via GitHub. The proof uses two imported contraction theorems as premises, in accordance with the request; it does not assume unrelated claims are needed.

## Mathematical dependencies

1. [Anthropic ETH project](https://github.com/anthropics/formal-math/tree/main/eth). The integer clique-contraction theorem is the consequence of Theorems A(b), B and D(b) recorded in [PaperIndex.lean](https://github.com/anthropics/formal-math/blob/main/eth/proof/PaperIndex.lean), blob `feb17e702ea525781ea3bb4755c3a9d5223e79b5`. Relevant aliases are listed in the paper. The project README blob is `0b3dcf4a858ff802b3275fc5999ffb134c74de60`. Both counted operations and state size are controlled; the proof explicitly accounts for polynomial simulation overhead and small-prime reconstruction.
2. [OpenAI, The Exponential Time Hypothesis is False, Appendix D](https://github.com/openai/math/blob/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-reduction.tex), blob `80389ac39d987133b71b2ddc2593e6fcdd99871a`. The Boolean contraction theorem is used for the polynomial-space dyadic-residue result, including its precision and degree bounds. [Formalization notes](https://github.com/openai/math/blob/main/lean/docs/378.md) describe the separately formalized SAT result; this paper does not claim that every application below is formally verified.
3. R. Kannan and A. Bachem, Polynomial algorithms for computing the Smith and Hermite normal forms of an integer matrix (1979), [DOI](https://doi.org/10.1137/0208040). Classical polynomial-bit integer normal forms provide integral rank factorizations.

## Related research and scope

- [ProveIt: sparse-plus-low-rank permanents and hafnians](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/incoming/sparse_lowrank_exact_research/main.tex), blob `1225688ae2446ce42e2d87b751a61fde3f9ecf4f`. This prior note uses the same clique theorem to handle cubic binary networks. The present derivation addresses explicit rational low-rank *pair interactions* and arbitrary finite spin alphabets; the different rank compression, heavy-site branch, graph core, and dyadic-space result are detailed in the paper.
- [AxiomMath ERH for totally real fields](https://github.com/AxiomMath/erh-totally-real), README blob `45d32957cf2ea12564176713cbfa745dd514d4a5`. Surveyed but not required for the proof.
- J. Wang, Exponential time complexity for contracting tensor networks, [DOI](https://doi.org/10.1093/comjnl/bxaf082). Related tensor-contraction complexity literature.

Other repository indexes consulted: OpenAI `CONTENTS.md` blob `7d4a8770643439016a70f23a4524d0ebacc78900`; Anthropic root `README.md` blob `3f0629d9ea71b866bfb52913c78a0309cddea0b1`; ProveIt `docs/incoming` listing. The main text separates classical tools, imported assumptions, and derived statements. These inspections and a targeted literature search do not establish historical priority.
