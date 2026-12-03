# Source review and dependency record

Read through GitHub on 3 December 2026. Catalogs may change after this date. The review was targeted at the CS categories and related designs; it was not an audit of all 393 research packages or all Lean proofs.

## ProveIt

- [Theorem catalog README](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/README.md), blob `3fc49f68cb0b21a621c63723ffae29fcd0d97249`: reviewed the CS listing, especially fast matrix algorithms, tensor rank, and convolution-related designs. The source reports research-package claims, not independent verification.
- [Web catalog README](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/README.md): reviewed catalog structure and the OpenAI/Anthropic algorithmic entries. Its pinned upstream snapshots are `3344da59991ed94f9ba711217b29c1d760badfa6` (OpenAI) and `487d55985d80f85f6b749248c513ec43eae38336` (Anthropic).
- [OpenAI CS category](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/README.md), blob `40b5c60b1e36e1288be84d5cc0bc0a0b2b353067`.
- [OpenAI 107.1](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/107-matrix-multiplication-with-exponent/107.1-an-upper-bound-of-9-4-for-the-matrix.md): square exponent bound over C. Used for the square-only arithmetic instantiation.
- [OpenAI 379.6](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/379.6-the-matrix-multiplication-exponent-is.md), blob `03bd503e376165221cec01f6d41f6672a0232268`: every-field square exponent in the catalog; relevant to rational arithmetic instantiation.
- [Exact rectangular matrix exponents package](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/theoretical-computer-science/fast-matrix-algorithms/exact_rectangular_matrix_exponents/exact_rectangular_matrix_exponents.tex), blob `6096ecba029f3947a73e111daf87ddf713a3b4f8`: the imported theorem labeled A04 states the exact rectangular exponent over every field. **Direct source of the stronger hypothesis**. The identifier A04 is internal to that paper; the later consequential-results catalog uses that identifier for a different result. We cite the file and equation rather than the ambiguous catalog number. We use the upper-bound part only. We have not independently audited this assertion.
- [Anthropic fine-grained algorithms statements](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/anthropic/theoretical-computer-science/fine-grained-algorithms/statements.md), blob `d7324932a038d53bf3eb03702dede6b15c693127`: AF-F14 gives the thin product online oracle. Reviewed; not a mathematical dependency of this design.
- [Design index](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/design/README.md): screened the matrix inverse, inner-product, weighted product, convolution, quantile, acted finger tree, BranchMode and separator contraction families to choose a different API.
- [Durable7 README](https://github.com/VladimirReshetnikov/Durable7/blob/main/README.md): reviewed persistent collection contracts, immutable branch semantics, and checkpoint-differential vectors. Inspiration, not code dependency.

## Related prior art

- Duraj, Kleiner, Polak and Vassilevska Williams, *Equivalences between triangle and range query problems*, SODA 2020, https://doi.org/10.1137/1.9781611975994.3 and https://arxiv.org/abs/1908.11819. Static range inversion, equality pair and triangle-counting equivalences (online queries on static arrays included); not a direct comparison to fully persistent bulk editing.
- Driscoll, Sarnak, Sleator and Tarjan, *Making data structures persistent*, JCSS 1989, https://doi.org/10.1016/0022-0000(89)90034-2. Classical persistence framework.
- Strassen, *Gaussian elimination is not optimal*, Numer. Math. 1969, https://doi.org/10.1007/BF02165411. Unconditional square multiplication.

Novelty boundary: the proposed integration of signed sparse-side bucket correction with two persistent block matrices and the resulting shape-dependent atomic batch bound. Sorting and blocking for dominance products, range trees, and fast matrix multiplication are established tools. The comparison baseline is explicitly specified, not a universal dynamic-data-structure lower bound or verified global literature record.
