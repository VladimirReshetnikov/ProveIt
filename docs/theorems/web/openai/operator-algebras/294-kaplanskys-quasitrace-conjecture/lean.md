# OpenAI 294. Kaplansky's quasitrace conjecture and failure of tensor-product stable finiteness: Lean proofs and exact formalization scope

[Web catalog](../../../README.md) › [OpenAI](../../README.md) › [Operator algebras](../README.md) › [294. Kaplansky's quasitrace conjecture and failure of tensor-product stable finiteness](README.md)

[Repository scope page](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/294.md).

Kaplansky's quasitrace conjecture predicts that every $2$-quasitrace on a $C^*$-algebra is a trace. The formalization constructs a separable $C^*$-algebra with normalized $2$-quasitraces and fixed positive contractions $a,b$ for which every such quasitrace satisfies $\mathrm{Re}(\tau(a+b)-\tau(a)-\tau(b))\ge1/144$. Thus none is additive on this pair.

The formalization also gives simple stably finite $C^*$-algebras whose spatial tensor product is properly infinite, a separable stably finite algebra with no tracial state, and a tensor-product example in which normalized $2$-quasitraces are lost. These are the stable-finiteness consequences named in the paper's title.

| Formalized result / declaration | Lean statement | Lean proof source | Configuration |
|---|---|---|---|
| `OAI.Kaplansky.kaplansky_quasitrace_counterexample` | [Nonadditive normalized $2$-quasitraces](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/KaplanskyQuasitrace.lean) | [`OAI.Kaplansky.kaplansky_quasitrace_counterexample`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Analysis/Kaplansky/Main.lean) | [Comparator](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/KaplanskyQuasitrace.json) |
| `OAI.KaplanskyConsequences.stable_finiteness_bundle` | [Tensor-product failure of stable finiteness and quasitrace consequences](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/KaplanskyStableFiniteness.lean) | [`OAI.KaplanskyConsequences.stable_finiteness_bundle`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Analysis/Kaplansky/StableFiniteness.lean) | [Comparator](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/KaplanskyStableFiniteness.json) |
