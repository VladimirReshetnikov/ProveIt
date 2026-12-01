# OpenAI 122. Quantitative trace-reconstruction bounds with a uniform decoder: Lean proofs and exact formalization scope

[Web catalog](../../../README.md) › [OpenAI](../../README.md) › [Theoretical computer science](../README.md) › [122. Quantitative trace-reconstruction bounds with a uniform decoder](README.md)

[Repository scope page](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/122.md).

The formalization proves superpolynomial sample lower bounds for exact worst-case reconstruction of binary words from independent deletion traces, with unrestricted computation and any fixed positive success probability. For every fixed deletion probability $q\in(0,1)$, sample complexity grows faster than every fixed power of the word length; the minimum total-variation distance between two one-trace laws decays faster than every inverse power.

More quantitatively, along sequences with $q^3\log n\to\infty$, the required number of samples is at least $n^{c\log(q^3\log n)}$ eventually for every fixed $0<c<1/(4\log2)$. All logarithms are natural.

| Formalized result / declaration | Lean statement | Lean proof source | Configuration |
|---|---|---|---|
| `OAI.TraceReconstruction.quantitative_sample_lower_bound`<br>`OAI.TraceReconstruction.superpolynomial_one_trace`<br>`OAI.TraceReconstruction.superpolynomial_sample_complexity` | [Quantitative and superpolynomial sample lower bounds for trace reconstruction](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/TraceReconstruction.lean) | [`OAI.TraceReconstruction.quantitative_sample_lower_bound`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/TraceReconstruction.lean); [`OAI.TraceReconstruction.superpolynomial_one_trace`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/TraceReconstruction.lean); [`OAI.TraceReconstruction.superpolynomial_sample_complexity`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/TraceReconstruction.lean) | [Comparator](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/TraceReconstruction.json) |
