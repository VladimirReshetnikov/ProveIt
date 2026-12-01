# OpenAI 091. Logarithmic and Lp Brunn–Minkowski inequalities and the B-conjecture: Lean proofs and exact formalization scope

[Web catalog](../../../README.md) › [OpenAI](../../README.md) › [Convex and metric geometry](../README.md) › [091. Logarithmic and Lp Brunn–Minkowski inequalities and the B-conjecture](README.md)

[Repository scope page](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/091.md).

The logarithmic Brunn–Minkowski conjecture asserts that logarithmic interpolation of origin-symmetric convex bodies preserves the geometric-mean lower bound for volume. The formalized result proves, for every dimension $n\ge1$, such bodies $K,L\subset\mathbb R^n$, and $0\le t\le1$, that their logarithmic Wulff combination has volume at least $|K|^{1-t}|L|^t$. It assumes neither boundary smoothness nor coordinatewise unconditionality.

| Formalized result / declaration | Lean statement | Lean proof source | Configuration |
|---|---|---|---|
| `OAI.LogBrunnMinkowski.main` | [Logarithmic Brunn–Minkowski inequality](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/LogBrunnMinkowski.lean) | [`OAI.LogBrunnMinkowski.main`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/LogVolume/BrunnMinkowski.lean) | [Comparator](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/LogBrunnMinkowski.json) |
