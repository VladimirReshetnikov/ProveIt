# OpenAI 212. Planar first-passage geometry and the absence of bigeodesics: Lean proofs and exact formalization scope

[Web catalog](../../../README.md) › [OpenAI](../../README.md) › [Probability and statistical mechanics](../README.md) › [212. Planar first-passage geometry and the absence of bigeodesics](README.md)

[Repository scope page](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/212.md).

The formalization proves differentiability of the planar first-passage time-constant norm for independent Gamma edge weights of every positive shape and rate. The norm is differentiable away from the origin, and its unit sphere has a $C^1$ boundary. This includes the exponential model, for which the linked statement also gives a unique supporting line at every boundary point.

The paper also claims strict convexity for the exponential limit shape. Strict convexity is outside these selected differentiability statements.

| Formalized result / declaration | Lean statement | Lean proof source | Configuration |
|---|---|---|---|
| `OAI.PlanarFPP.manuscriptMain` | [Differentiability of the exponential first-passage limit shape](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/PlanarFirstPassage.lean) | [`OAI.PlanarFPP.manuscriptMain`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/FirstPassage/BoundaryCurve.lean) | [Comparator](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/PlanarFirstPassage.json) |
| `OAI.GammaFPP.gamma_differentiability` | [Differentiability for every positive Gamma edge-weight law](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/GammaPassage.lean) | [`OAI.GammaFPP.gamma_differentiability`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GammaPassage/Differentiability.lean) | [Comparator](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/GammaPassage.json) |
