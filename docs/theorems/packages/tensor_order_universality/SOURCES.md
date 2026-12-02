# Sources inspected and proof dependencies

Date of inspection: 1 December 2026. Repository resources were read through the GitHub connection. The research note uses two asserted results from the requested preprint and, for the optional border extension, its closure lemma (also reproved in the note). The assumption of correctness is the user's requested research premise.

## Primary source: OpenAI Math

- [Euclidean geometry in the asymptotic spectrum of tensors, November 24, 2026 edition](https://github.com/openai/math/tree/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026).
- [`README.md`](https://github.com/openai/math/blob/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/README.md), blob `be4db1541e858fefe0545a95d303a6dbf0e10ec0`.
- [`build/intro.tex`](https://github.com/openai/math/blob/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/intro.tex), blob `badaa033ae1b8c48848922d57a6ac5d4e6aaebac`. Theorem 1.1 (`thm:main`): Euclidean prices, compatibility and normalization. We use the finite-dimensional case for distinct sites, and segment and triangle mean widths.
- [`build/prices.tex`](https://github.com/openai/math/blob/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/prices.tex), blob `408773173318cb2dc09b5d288d021c969b7fed76`. Lemma 2.1 (`lem:spectral-closure`, lines 133 onward): closure of price sublevels; Lemma 2.2 (`lem:spectral-comparison`, lines 172 onward): strict spectral comparison with a constant full-diagonal multiplier. The latter is used to prove the achievable rate-one direction without catalysts.
- The Lean formalization status is described in the manuscript README and ProveIt family 379 `lean.md`. This research note does not claim to formalize the source theorem or to extend its Lean verification.

## ProveIt

- [Main theorem collection](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems); inspected its README package index (blob `b9b3283fbd1545b3de0c9d2c344f770c455ee0eb`).
- [Web theorem catalog](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/web); inspected README (blob `985b403abcdc6749a166aefe6a974b19fb85d911`) and OpenAI vendor index.
- [Family 379](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its), with seven linked manuscripts. In particular, inspected [379.1 statement inventory](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/379.1-euclidean-geometry-in-the-asymptotic.md) (blob `f6a58c284d1bd7de5a938ce2659547c8286bfc15`, relevant excerpts), and [Lean scope](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/lean.md) (relevant excerpts).
- The web catalog reports that OpenAI source links are pinned to commit `3344da59991ed94f9ba711217b29c1d760badfa6`.
- This was a focused survey of the main index and relevant web family, not an exhaustive reading of the hundreds of packages or thousands of theorem statements.

## Related research (not used as proof inputs)

- Péter Vrana and Jeroen Zuiddam, [The asymptotic spectrum of tensors is connected](https://arxiv.org/abs/2611.34664), November 2026.
- Huanyi Zhou, [Asymptotic Spectral Geometry and the Complexity of Tensors](https://arxiv.org/abs/2611.38525), November 2026.

A focused search for finite-poset embeddings and grouping-invisible asymptotic tensor conversions did not identify the specific result of this note. This is not an exhaustive priority search. No claim of resolving a previously named open conjecture is made.
