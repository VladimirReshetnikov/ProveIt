# OpenAI 272. Entanglement without distillable secret key: Lean proofs and exact formalization scope

[Web catalog](../../../README.md) › [OpenAI](../../README.md) › [Mathematical physics](../README.md) › [272. Entanglement without distillable secret key](README.md)

[Repository scope page](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/272.md).

The paper's entanglement construction yields counterexamples to PPT-composition claims. The linked formalization covers these consequences: two explicitly specified PPT maps on $10\times10$ complex matrices have a composition that is not entanglement breaking, and the nonzero Choi matrix of that composition has no nonzero product vector in its range. A separate trace-preserving PPT channel on $21\times21$ matrices has a square that is not entanglement breaking.

The paper's zero-distillable-secret-key statement is outside these two selected Comparator statements.

| Formalized result / declaration | Lean statement | Lean proof source | Configuration |
|---|---|---|---|
| `OAI.DimensionTen.exists_channel_fin21` | [PPT channel on dimension 21 whose square is not entanglement breaking](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/DimensionTenChannel.lean) | [`OAI.DimensionTen.exists_channel_fin21`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Analysis/Quantum/DimensionTen/Channel.lean) | [Comparator](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/DimensionTenChannel.json) |
| `OAI.DimensionTen.main_pair` | [Dimension-ten PPT pair with non-entanglement-breaking composition](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/DimensionTenPair.lean) | [`OAI.DimensionTen.main_pair`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Analysis/Quantum/DimensionTen/Main.lean) | [Comparator](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/DimensionTenPair.json) |
