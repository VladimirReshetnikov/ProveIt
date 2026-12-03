# Source audit

Inspected via the GitHub connector, main branch, 2 December 2026:

- [Top-level theorem index](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/README.md), blob `b43307411e817128f5c7392ef6c8108268ddf312`.
- [Web catalog overview](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/README.md), blob `7c6887e3d6f9ab18c41c51a935a7d66ac425dd01`.
- [Web OpenAI theoretical computer science index](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/README.md).
- [Anthropic fine-grained algorithms statements](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/anthropic/theoretical-computer-science/fine-grained-algorithms/statements.md), inspected as an alternative candidate; not a dependency.
- [Local low-rank matrix-product verifier](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/theoretical-computer-science/rank_error_verification/paper.tex), blob `49837da050354c1092b36f65581847bc89f25d3e`. Principal source: Sections 1–4, Input R, folded syndrome and banded-product evaluation.
- [Web family 107](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/web/openai/theoretical-computer-science/107-matrix-multiplication-with-exponent), entries 107.1, 107.2, 107.3; context for recent multiplication bounds.
- [Web family 379.6](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/379.6-the-matrix-multiplication-exponent-is.md), blob `03bd503e376165221cec01f6d41f6672a0232268`. Square exponent theorem, used for comparison; the stronger exact rectangular expression is assumed as stated in the local package, not inferred from this square result.

The web catalog pins OpenAI sources to `3344da59991ed94f9ba711217b29c1d760badfa6`.

## Prior work consulted

- M. A. Forbes and A. Shpilka, *On Identity Testing of Tensors, Low-Rank Recovery and Compressed Sensing*, STOC 2012, [author preprint](https://www.cs.tau.ac.il/~shpilka/publications/ForbesShpilka11.pdf). Its abstract states the O(r n^2 + r^3 n) arithmetic recovery bound; diagonal sparse recovery and folded measurements are prior work.
- R. M. Roth, *Maximum-rank array codes and their application to crisscross error correction*, IEEE Transactions on Information Theory 37 (1991), 328–336.
- R. M. Roth, *On Decoding Rank-Metric Codes over Large Fields*, [author manuscript](https://ronny.cswp.cs.technion.ac.il/wp-content/uploads/sites/54/2017/11/infmrd.pdf), establishes prior art on diagonal-interleaved MDS rank-metric decoding. We do not claim an exhaustive comparison to every decoder.

No repository modifications were made. Imported mathematical claims are treated as stipulated assumptions, not independently certified.
