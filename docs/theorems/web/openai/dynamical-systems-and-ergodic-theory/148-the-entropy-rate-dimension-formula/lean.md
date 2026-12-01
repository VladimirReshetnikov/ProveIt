# OpenAI 148. The entropy-rate dimension formula for self-similar measures: Lean proofs and exact formalization scope

[Web catalog](../../../README.md) › [OpenAI](../../README.md) › [Dynamical systems and ergodic theory](../README.md) › [148. The entropy-rate dimension formula for self-similar measures](README.md)

[Repository scope page](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/148.md).

The formalization proves $\dim_H\mu=\min\{1,h_{\mathrm{RW}}/\chi\}$ for the lower Hausdorff dimension of every finite real self-similar probability measure with positive weights and nonzero contraction ratios of absolute value below one. Here $h_{\mathrm{RW}}$ is the entropy rate of random affine compositions and $\chi$ is the corresponding Lyapunov exponent in the same logarithmic base. Ratios may be signed and unequal, and exact overlaps are allowed.

It also gives two consequences without exact overlaps: the usual entropy-over-Lyapunov formula for a common positive contraction ratio, and the attractor formula $\dim_H K=\min\{1,s\}$, where $s\ge0$ is the unique solution of $\sum_i|r_i|^s=1$. Absolute continuity is outside these statements.

| Formalized result / declaration | Lean statement | Lean proof source | Configuration |
|---|---|---|---|
| `OAI.EntropyRateDimension.entropy_rate_dimension` | [Entropy-rate dimension formula](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SelfSimilar.lean) | [`OAI.EntropyRateDimension.entropy_rate_dimension`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/MeasureTheory/SelfSimilar/Main.lean) | [Comparator](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SelfSimilar.json) |
| `OAI.EntropyRateDimension.Extensions.homogeneous_dimension_direct`<br>`OAI.CorSetReference.cor_set` | [Homogeneous-measure and self-similar-attractor dimension formulas](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SelfSimilarCorollaries.lean) | [`OAI.EntropyRateDimension.Extensions.homogeneous_dimension_direct`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/MeasureTheory/SelfSimilar/DimensionCorollaries.lean); [`OAI.CorSetReference.cor_set`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/MeasureTheory/SelfSimilar/DimensionCorollaries.lean) | [Comparator](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SelfSimilarCorollaries.json) |
