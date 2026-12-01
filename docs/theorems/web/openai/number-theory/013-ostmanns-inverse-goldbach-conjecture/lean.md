# OpenAI 013. Ostmann’s inverse Goldbach conjecture: Lean proofs and exact formalization scope

[Web catalog](../../../README.md) › [OpenAI](../../README.md) › [Number theory](../README.md) › [013. Ostmann’s inverse Goldbach conjecture](README.md)

[Repository scope page](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/013.md).

The formalization proves Ostmann's inverse Goldbach conjecture. For any two sets $A,B$ of nonnegative integers, each containing at least two elements, the symmetric difference between their sumset $A+B$ and the set of primes is infinite. Thus no set differing from the primes by only finitely many elements can be decomposed as such a sumset. The linked statements include the full result and its two-infinite-summands case.

| Formalized result / declaration | Lean statement | Lean proof source | Configuration |
|---|---|---|---|
| `OAI.Ostmann.inverseGoldbach`<br>`OAI.Ostmann.twoInfiniteSummandsImpossible` | [Ostmann's inverse Goldbach theorem and the infinite-summands case](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/OstmannComplete.lean) | [`OAI.Ostmann.inverseGoldbach`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/NumberTheory/Ostmann/Complete.lean); [`OAI.Ostmann.twoInfiniteSummandsImpossible`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/NumberTheory/Ostmann/Complete.lean) | [Comparator](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/OstmannComplete.json) |
| `OAI.Ostmann.main` | [Additive indecomposability of the primes up to finite changes](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/OstmannPrimes.lean) | [`OAI.Ostmann.main`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/NumberTheory/Ostmann/Main.lean) | [Comparator](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/OstmannPrimes.json) |
