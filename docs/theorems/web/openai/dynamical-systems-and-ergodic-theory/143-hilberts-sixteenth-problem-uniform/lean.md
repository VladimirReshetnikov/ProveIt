# OpenAI 143. Hilbert's sixteenth problem: uniform bounds for limit cycles: Lean proofs and exact formalization scope

[Web catalog](../../../README.md) › [OpenAI](../../README.md) › [Dynamical systems and ergodic theory](../README.md) › [143. Hilbert's sixteenth problem: uniform bounds for limit cycles](README.md)

[Repository scope page](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/143.md).

For the quintic Liénard system $x'=y-F(x)$, $y'=-x$, the formalized result proves that every real polynomial $F$ of degree at most five yields at most two limit cycles, and that some such $F$ yields exactly two. Limit cycles are isolated images of nonconstant periodic solutions. No sign, parity, hyperbolicity, or amplitude restriction is imposed.

| Formalized result / declaration | Lean statement | Lean proof source | Configuration |
|---|---|---|---|
| `OAI.QuinticLienard.main` | [Exact two-cycle bound for quintic Liénard systems](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/QuinticLienard.lean) | [`OAI.QuinticLienard.main`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Analysis/LienardCycles/Main.lean) | [Comparator](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/QuinticLienard.json) |
