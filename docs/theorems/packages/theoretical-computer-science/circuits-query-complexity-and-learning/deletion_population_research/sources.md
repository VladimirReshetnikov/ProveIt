# Sources and dependency audit

Accessed 2 December 2026 through the GitHub connector.

- ProveIt `docs/theorems/README.md`: blob `566daa5246aaf4f1ff387c0f98e6260feab3d0ea`; theoretical computer science package list (143 packages). Package titles were searched for trace reconstruction, population recovery, and deletion channel. No matching title was returned.
- ProveIt `docs/theorems/RESULTS.md`: blob `8af71def3c5749f88b333f884d6273fc330ec656`; relevant theorem-index excerpts consulted for existing complexity work, including exact counting, tensor rank, matrix multiplication, and projected constraints. This was a selective inspection, not a full proof audit.
- ProveIt `docs/theorems/web/README.md`: blob `7c6887e3d6f9ab18c41c51a935a7d66ac425dd01`; vendor and family coverage.
- `docs/theorems/web/openai/theoretical-computer-science/README.md`: family index.
- OpenAI family 122, `122.3-quantitative-lower-bounds-for-trace.md`: source of Theorem 2.1 (accepted lower bound). [Catalog entry](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/122-quantitative-trace-reconstruction/122.3-quantitative-lower-bounds-for-trace.md). Original pinned commit: `3344da59991ed94f9ba711217b29c1d760badfa6`.
- OpenAI family 122, `122.1-uniform-quasipolynomial-time-trace.md`: source of Theorem 2.2 (accepted upper bound). [Catalog entry](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/122-quantitative-trace-reconstruction/122.1-uniform-quasipolynomial-time-trace.md). Same pinned commit.
- F. Ban, X. Chen, A. Freilich, R. A. Servedio, S. Sinha. Beyond trace reconstruction: Population recovery from the deletion channel. FOCS 2019. https://arxiv.org/abs/1904.05532 (abstract and author publication page checked).
- F. Ban, X. Chen, R. A. Servedio, S. Sinha. Efficient average-case population recovery in the presence of insertions and deletions. 2019. https://arxiv.org/abs/1907.05964 (abstract checked).

## Logical dependencies

Theorem 1.1(1)–(2) and Section 5's asymptotic bounds use only the imported quantitative lower bound (Theorem 2.1) plus the hard-pair extraction lemma and unconditional product-channel amplification. Theorem 1.1(3) and Corollary 7.2 use the imported uniform decoder (Theorem 2.2). Theorems in Sections 4, 6 and the main learning theorem in Section 7 are unconditional statements for finite seed channels. The sharp upper bound in Section 4 and the threshold upper bound in Section 6 use observable block boundaries. No other recent theorem is needed.
