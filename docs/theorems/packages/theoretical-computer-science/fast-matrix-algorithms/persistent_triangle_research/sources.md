# Source provenance and limited novelty audit

Inspected on 2 December 2026 via GitHub repository access. The ProveIt URLs refer to `main`; the recorded content-object SHAs identify the retrieved files or directories, not necessarily a single repository commit. The web catalog identifies its upstream snapshot commits independently. The public literature search was targeted, not exhaustive.

| Source | Retrieved object SHA / upstream commit | Use |
|---|---|---|
| [ProveIt docs/theorems/README.md](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/README.md) | `39ef9fa9859ab261324e7c3de8eca6508674b547` | Local package index, inspected for overlap |
| [ProveIt docs/theorems/web/README.md](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/README.md) | `985b403abcdc6749a166aefe6a974b19fb85d911` | Catalog scope, snapshot date and pins |
| [OpenAI TCS index](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/README.md) | `40b5c60b1e36e1288be84d5cc0bc0a0b2b353067` | Source selection |
| [OpenAI 107.1 catalog](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/107-matrix-multiplication-with-exponent/107.1-an-upper-bound-of-9-4-for-the-matrix.md) | `a724fc011f4ff461bb242f47c2955148c99787ce` | Matrix multiplication theorem and exact-rank setup |
| [OpenAI 107.1 original proof, lines 652–697](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Matrix-Multiplication-Nine-Fourths-October-2-2026/build/paper.tex#L652-L697) | upstream `3344da59991ed94f9ba711217b29c1d760badfa6`; blob `4492e66c707b9329f763c46e7cc113ff21d2edc0` | Explicit rank exponent <= 9/4, fixed bilinear decomposition, algebraic-coefficient remark |
| [Anthropic A2 statements](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/anthropic/theoretical-computer-science/fine-grained-algorithms/statements.md) | `d7324932a038d53bf3eb03702dede6b15c693127`; upstream catalog pin `487d55985d80f85f6b749248c513ec43eae38336` | AF-F14 (Corollary 26): preprocessing O(P^2/D^0.063), query O(D^0.437) when P>=D^18; AF-F12 (Theorem 24): general tradeoff |
| [Local witness index paper](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/theoretical-computer-science/proveit_asymptotic_complexity_2026-12-01_2/witness_index/paper.tex) | main, selected relevant theorem/context inspected | Prior related thin-product reporting and dynamic weights on a fixed support envelope |

Other catalog entries were considered during selection, including AF-E01 (subexponential counting) and the OpenAI theoretical-computer-science family index. They are not hypotheses of the manuscript.

## Relevant external prior work

- Duraj, Kleiner, Polak, Vassilevska Williams, *Equivalences between triangle and range query problems*, SODA 2020, [DOI](https://doi.org/10.1137/1.9781611975994.3), [arXiv abstract](https://arxiv.org/abs/1908.11819). The abstract explicitly reports the equivalence of its offline range-query problems to static per-edge triangle counting and the static exponent 2 omega/(omega+1). Thus the static exponent formula and the general range-query equivalence idea are not new. The particular two-independent-version-tree compiler and reverse insertion-only trace reduction are the focus of this note, rather than a claim to rediscover or supersede the existing range-query class.
- Kara, Ngo, Nikolic, Olteanu, Zhang, *Counting triangles under updates in worst-case optimal time*, ICDT 2019, [DOI](https://doi.org/10.4230/LIPIcs.ICDT.2019.4). Their online dynamic problem has a square-root update bound and conditional optimality in the stated model. Our batches know the entire batch and return answers at its end. No contradiction to online lower bounds is claimed.
- Kopelowitz, Pettie and Porat, *Dynamic Set Intersection*, [publication text](https://web.eecs.umich.edu/~pettie/papers/DynamicSetIntersection.pdf). Related dynamic intersection problem; not an ingredient of the proof.

## Status

The two newly catalogued numerical algorithmic results are assumed correct. The reduction and its exponent equality are independent of those assumptions; the numerical time bounds use them. A limited search for offline dynamic triangle traces, persistent version-tree set intersections, and per-edge triangle range equivalences did not locate the exact combined formulation. It does not constitute an exhaustive literature review or establish global novelty. No Lean build was run; the verification code is a finite regression suite, and no empirical claim is made about the asymptotic multiplication kernels.
