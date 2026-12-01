# OpenAI 012. Independent largest prime factors of consecutive integers: Lean proofs and exact formalization scope

[Web catalog](../../../README.md) › [OpenAI](../../README.md) › [Number theory](../README.md) › [012. Independent largest prime factors of consecutive integers](README.md)

[Repository scope page](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/012.md).

Let $P^+(n)$ be the largest prime factor of $n$. The formalization proves the joint Dickman law in ordinary natural density: for every $0<a,b<1$, the density of integers satisfying $P^+(n)\le n^a$ and $P^+(n+1)\le n^b$ tends to $\rho(1/a)\rho(1/b)$, where $\rho$ is the Dickman function.

It also proves that each of the orderings $P^+(n)<P^+(n+1)$ and $P^+(n+1)<P^+(n)$ has natural density $1/2$.

| Formalized result / declaration | Lean statement | Lean proof source | Configuration |
|---|---|---|---|
| `OAI.JointDickmanPaper.joint_law`<br>`OAI.JointDickmanPaper.increasing_order`<br>`OAI.JointDickmanPaper.decreasing_order` | [Joint Dickman law and equal ordering densities for consecutive integers](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/JointDickman.lean) | [`OAI.JointDickmanPaper.joint_law`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/NumberTheory/JointDickman/PaperMain.lean); [`OAI.JointDickmanPaper.increasing_order`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/NumberTheory/JointDickman/PaperMain.lean); [`OAI.JointDickmanPaper.decreasing_order`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/NumberTheory/JointDickman/PaperMain.lean) | [Comparator](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/JointDickman.json) |
