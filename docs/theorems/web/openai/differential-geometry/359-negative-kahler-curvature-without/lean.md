# OpenAI 359. Negative Kähler curvature without bounded holomorphic coordinates: Lean proofs and exact formalization scope

[Web catalog](../../../README.md) › [OpenAI](../../README.md) › [Differential geometry](../README.md) › [359. Negative Kähler curvature without bounded holomorphic coordinates](README.md)

[Repository scope page](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/359.md).

The formalized result constructs a nonempty contractible complex threefold with a complete Kähler metric whose real sectional curvatures lie between two fixed negative constants. Nevertheless, it has no system of bounded holomorphic coordinates and is not biholomorphic to a bounded domain. The metric is obtained from an explicitly controlled potential. This is the negatively pinched construction; the different companion with only one-sided curvature control is separate.

| Formalized result / declaration | Lean statement | Lean proof source | Configuration |
|---|---|---|---|
| `OAI.PinchedHartogs.main_theorem`<br>`OAI.PinchedHartogs.controlled_potential`<br>`OAI.PinchedHartogs.metric_transfer` | [Negatively pinched Kähler threefold without bounded coordinates](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/PinchedKahler.lean) | [`OAI.PinchedHartogs.main_theorem`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/Kahler/Main.lean); [`OAI.PinchedHartogs.controlled_potential`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/Kahler/Main.lean); [`OAI.PinchedHartogs.metric_transfer`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/Kahler/Main.lean) | [Comparator](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/PinchedKahler.json) |
