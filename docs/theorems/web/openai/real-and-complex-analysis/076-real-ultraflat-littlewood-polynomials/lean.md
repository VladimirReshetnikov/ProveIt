# OpenAI 076. Real ultraflat Littlewood polynomials and unbounded binary merit factors: Lean proofs and exact formalization scope

[Web catalog](../../../README.md) › [OpenAI](../../README.md) › [Real and complex analysis](../README.md) › [076. Real ultraflat Littlewood polynomials and unbounded binary merit factors](README.md)

[Repository scope page](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/076.md).

The formalization gives real Littlewood polynomials of every sufficiently large length whose maximum modulus on the unit circle is at most $(1+\eta)\sqrt N$ for any fixed $\eta>0$. Thus the smallest possible maximum is asymptotically minimal through all integer lengths.

A further statement chooses one family of real sign polynomials for all lengths such that, for every fixed finite $p>0$, the $L^p$ mean of $\bigl||P_N(z)|/\sqrt N-1\bigr|$ on the unit circle tends to zero. The results are existential and do not give an effective convergence rate or a signing algorithm.

| Formalized result / declaration | Lean statement | Lean proof source | Configuration |
|---|---|---|---|
| `OAI.AsymptoticallyMinimalLittlewood.main` | [Asymptotically minimal Littlewood maximum](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/AsymptoticallyMinimalLittlewood.lean) | [`OAI.AsymptoticallyMinimalLittlewood.main`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Analysis/Littlewood/Main.lean) | [Comparator](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/AsymptoticallyMinimalLittlewood.json) |
| `OAI.AsymptoticallyMinimalLittlewoodFiniteFlatness.main` | [Finite-exponent flatness of one all-length Littlewood family](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/LittlewoodFiniteFlatness.lean) | [`OAI.AsymptoticallyMinimalLittlewoodFiniteFlatness.main`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Analysis/Littlewood/FiniteFlatness.lean) | [Comparator](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/LittlewoodFiniteFlatness.json) |
