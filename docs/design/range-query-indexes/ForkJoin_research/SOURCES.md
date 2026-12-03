# Source and dependency audit

Repository materials retrieved using the GitHub connector on 3 December 2026. The review was targeted, not an exhaustive reading of the 393 packages in the then-visible catalog.

## ProveIt

- [Theorem index](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/README.md), [result list](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/RESULTS.md): screened CS result families and located the relevant rectangular and persistent-product packages. The README describes the packages as not yet checked or formalized.
- [Exact rectangular matrix exponents](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/packages/theoretical-computer-science/fast-matrix-algorithms/exact_rectangular_matrix_exponents): imported A04, exact formula sorted x >= y >= z > 0, omega(x,y,z) = x+y+max(0,(x+y)z-xy)^2/(4xyz), and balanced law. Only upper bounds are required here. The conditional results treat this as an assumption, per the task.
- [Static complexity of fully persistent sparse products](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/packages/theoretical-computer-science/fast-matrix-algorithms/persistent_triangle_research): closest internal source; offline interval-record compiler, sparse product and static query results. ForkJoin uses a different online representation: stable ordered signed Euler entry/exit markers and a pooled dynamic tape of spatial prefixes.
- [Existing design index](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/design/README.md): compared scope against BranchGram, its range and product variants, BranchConv, weighted-product, quantile, persistent matrix inverse, BranchMode and persistent separator-contraction indexes. No exhaustive claim about all their capabilities is intended.

## Web subdirectory (explicitly reviewed)

- [Web catalog README](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/README.md), [OpenAI CS index](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/README.md), [379.6](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/379.6-the-matrix-multiplication-exponent-is.md): square exponent 9/4; family 379 context. The full rectangular formula is taken explicitly from the internal A04 package.
- [Anthropic fine-grained algorithms](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/web/anthropic/theoretical-computer-science/fine-grained-algorithms): AF-F14 thin-product oracle considered as an alternative but not needed for the claims here.
- [Hexagon complexity catalog](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/hexagon_complexity_catalog.tex): screened selected entries; no additional theorem imported.
- [OpenAI formalization scope](https://github.com/openai/math/blob/main/lean/docs/107.md): division-free formal arithmetic model. The paper spells out the conversion to fixed bilinear rational kernels and bounded-integer modular execution, rather than assuming that a field-operation count automatically implies a word-RAM time count.

## External prior art and implementation context

- L. Duraj, K. Kleiner, A. Polak and V. Vassilevska Williams, [Equivalences between triangle and range query problems](https://doi.org/10.1137/1.9781611975994.3), SODA 2020, Section 5. The static block-pair, light/heavy and fringe method and the baseline square-block workload formula are credited to this work. The authors already allow improved rectangular bounds. The comparison substitutes the supplied square exponent into their square-block bound, then derives a strict explicit saving using the full rectangular formula. It is not a lower bound on all algorithms.
- [Durable7 README](https://github.com/VladimirReshetnikov/Durable7/blob/main/README.md): reviewed the collection families, persistence and complexity-parity caveats. The proposed owner/handle interface does not promise the same concurrency semantics as Durable7's immutable collections.
- Further references are in the paper bibliography. No repository content was modified.
