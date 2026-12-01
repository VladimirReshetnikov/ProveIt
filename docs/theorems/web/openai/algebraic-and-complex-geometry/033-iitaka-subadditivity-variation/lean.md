# OpenAI 033. Iitaka subadditivity, variation, and logarithmic additivity: Lean proofs and exact formalization scope

[Web catalog](../../../README.md) › [OpenAI](../../README.md) › [Algebraic and complex geometry](../README.md) › [033. Iitaka subadditivity, variation, and logarithmic additivity](README.md)

[Repository scope page](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/033.md).

The paper studies logarithmic Kodaira additivity for connected-fiber morphisms of smooth projective reduced simple-normal-crossing pairs that are smooth on all boundary strata away from the base boundary. The linked formalization proves the negative-fiber branch: for a very general base point, if the logarithmic Kodaira dimension of the fiber is $-\infty$, then the total logarithmic Kodaira dimension equals the sum of the base and fiber dimensions and is $-\infty$. Every positive-degree logarithmic pluriform section on the total space then vanishes.

The finite-dimension and negative-base branches of the paper's additivity theorem are outside this selected statement.

| Formalized result / declaration | Lean statement | Lean proof source | Configuration |
|---|---|---|---|
| `OAI.ReverseLogKodaira.SmoothProjectiveVariety.veryGenerally_fiber_negative_branch` | [Logarithmic Kodaira additivity in the negative-fiber branch](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/LogKodairaFiberNegative.lean) | [`OAI.ReverseLogKodaira.SmoothProjectiveVariety.veryGenerally_fiber_negative_branch`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/AlgebraicGeometry/LogKodaira/FiberNegative.lean) | [Comparator](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/LogKodairaFiberNegative.json) |
