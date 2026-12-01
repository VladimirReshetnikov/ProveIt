# OpenAI 121. Almost-linear approximation of edit distance: Lean proofs and exact formalization scope

[Web catalog](../../../README.md) › [OpenAI](../../README.md) › [Theoretical computer science](../README.md) › [121. Almost-linear approximation of edit distance](README.md)

[Repository scope page](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/121.md).

The formalization gives a randomized $(1+\varepsilon)$-approximation for unit-cost edit distance between explicitly stored integer strings, for every fixed rational $0<\varepsilon<1$. Its estimate is at least the true distance and at most $(1+\varepsilon)$ times it with probability at least $2/3$; equal strings return zero on every execution.

For total length at most $N$ and integer symbols bounded by a fixed polynomial in $N$, expected work is at most $(N+2)^{1+\eta}$ for every fixed $\eta>0$ and all sufficiently large $N$. Space is polynomially bounded on every execution.

| Formalized result / declaration | Lean statement | Lean proof source | Configuration |
|---|---|---|---|
| `OAI.EditApproximation.almostLinearEditDistanceRawBand` | [Almost-linear randomized approximation of edit distance](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/EditApproximation.lean) | [`OAI.EditApproximation.almostLinearEditDistanceRawBand`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/EditApproximation/Specification/RawBandMain.lean) | [Comparator](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/EditApproximation.json) |
