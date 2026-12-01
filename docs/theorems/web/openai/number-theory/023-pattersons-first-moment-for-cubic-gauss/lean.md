# OpenAI 023. Patterson's first moment for cubic Gauss sums: Lean proofs and exact formalization scope

[Web catalog](../../../README.md) › [OpenAI](../../README.md) › [Number theory](../README.md) › [023. Patterson's first moment for cubic Gauss sums](README.md)

[Repository scope page](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/023.md).

Patterson's first-moment conjecture concerns the average of normalized cubic Gauss sums over primary Eisenstein primes. The formalization proves the sharp-cutoff asymptotic with main term $\frac65c_*X^{5/6}/\log X$, where $c_*=(2\pi)^{2/3}/(3\Gamma(2/3))$. It also proves the corresponding angular comparison for every integer Fourier mode and cancellation of order $o(X^{5/6}/\log X)$ for each fixed nonzero mode. All primary Eisenstein primes are included, without an extra conjectural premise.

| Formalized result / declaration | Lean statement | Lean proof source | Configuration |
|---|---|---|---|
| `OAI.CubicFirstMoment.patterson_firstMoment`<br>`OAI.CubicFirstMoment.patterson_angularComparison`<br>`OAI.CubicFirstMoment.patterson_angularCancellation` | [Patterson first moment and angular cancellation](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/PattersonFirstMoment.lean) | [`OAI.CubicFirstMoment.patterson_firstMoment`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/NumberTheory/CubicMoment/Theta/CubicThetaMains.lean); [`OAI.CubicFirstMoment.patterson_angularComparison`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/NumberTheory/CubicMoment/Theta/CubicThetaMains.lean); [`OAI.CubicFirstMoment.patterson_angularCancellation`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/NumberTheory/CubicMoment/Theta/CubicThetaMains.lean) | [Comparator](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/PattersonFirstMoment.json) |
