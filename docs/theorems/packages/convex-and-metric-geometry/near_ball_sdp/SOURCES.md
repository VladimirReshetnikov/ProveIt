# Source record

Repository directories inspected via GitHub connector:
- https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems
- https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/web

Catalog index blobs returned by the connector:
- `docs/theorems/README.md`: `0e27d0c72f87296dde2768a82ccdacdc537594f2`
- `docs/theorems/web/README.md`: `7c6887e3d6f9ab18c41c51a935a7d66ac425dd01`

## Imported hypotheses

1. OpenAI family 126.1, shifted matching PSD rank. Only the fixed shift rho=3/4 is used. [Catalog statement](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/126-exponential-semidefinite-complexity/126.1-exponential-psd-rank-of-positively.md). [Pinned original statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Exponential-PSD-rank-of-positively-shifted-matching-matrices-October-5-2026/build/source/sections/introduction.tex#L37-L44).
2. OpenAI family 113.1, perfect matching FPRAS for unweighted simple graphs. Only the weak-membership algorithm depends on this hypothesis. [Catalog statement](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/113-approximate-counting-and-entropy/113.1-a-fully-polynomial-randomized.md). [Pinned original statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-Fully-Polynomial-Randomized-Approximation-Scheme-for-Perfect-Matchings-in-General-Graphs-September-23-2026/build/main.tex#L132-L143).

## Related ProveIt work inspected

- [Regular graph SDP threshold](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/theoretical-computer-science/regular_graph_sdp_threshold/paper.tex): same shifted PSD-rank premise but different geometric target and metric.
- [Near-Euclidean hyperbolicity cones](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/RESULTS.md#nearly_euclidean_hyperbolicity): cataloged nonrepresentability result, not an imported premise here.

## Literature context

- Gouveia, Parrilo, Thomas, Lifts of Convex Sets and Cone Factorizations, Mathematics of Operations Research 38 (2013), 248–264, https://doi.org/10.1287/moor.1120.0575
- Gouveia, Parrilo, Thomas, Approximate cone factorizations and lifts of polytopes, https://arxiv.org/abs/1308.2162
- Li and Shu, Bounds on the Semidefinite Programming Complexity of the Euclidean Ball, https://arxiv.org/abs/2609.21089

Targeted searches for smooth convex bodies with high PSD lift complexity and near-ball robust approximations were conducted. No assertion of exhaustive prior-art search or independent verification of the imported claims is made. No repository files were modified.
