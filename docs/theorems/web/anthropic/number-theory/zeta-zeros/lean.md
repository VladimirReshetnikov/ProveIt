# A1. Zeta zeros, Dirichlet L-functions, and zeros of ξ′: Lean

[Web catalog](../../../README.md) › [Anthropic](../../README.md) › [Number theory](../README.md) › [A1](README.md)

Natural-language statements: [`statements.md`](statements.md).

## Notation and quantifiers for AF-Z01–AF-Z17

| ID | Lean declaration, in the linked proof file |
|---|---|
| AF-Z01 | [`two_thirds_on_critical_line`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/zeta23/Solution.lean#L52) |
| AF-Z02 | [`two_thirds_on_critical_line_cumulative`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/zeta23/Solution.lean#L56) |
| AF-Z03 | [`two_thirds_simple_on_critical_line`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/zeta23/Solution.lean#L60) |
| AF-Z04 | [`two_thirds_simple_on_critical_line_cumulative`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/zeta23/Solution.lean#L64) |
| AF-Z05 | [`five_sixths_distinct`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/zeta23/Solution.lean#L68) |
| AF-Z06 | [`five_sixths_distinct_cumulative`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/zeta23/Solution.lean#L72) |
| AF-Z07 | [`montgomery_taylor_on_critical_line`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/zeta23/Solution.lean#L76) |
| AF-Z08 | [`montgomery_taylor_simple_on_critical_line_mult`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/zeta23/Solution.lean#L82) |
| AF-Z09 | [`montgomery_taylor_simple_on_critical_line_mult_cumulative`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/zeta23/Solution.lean#L88) |
| AF-Z10 | [`montgomery_taylor_distinct_mult`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/zeta23/Solution.lean#L94) |
| AF-Z11 | [`montgomery_taylor_distinct_mult_cumulative`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/zeta23/Solution.lean#L100) |
| AF-Z12 | [`dirichlet_two_thirds_on_critical_line`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/zeta23/Solution.lean#L106) |
| AF-Z13 | [`dirichlet_two_thirds_simple_on_critical_line`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/zeta23/Solution.lean#L111) |
| AF-Z14 | [`dirichlet_five_sixths_distinct`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/zeta23/Solution.lean#L116) |
| AF-Z15 | [`dirichlet_montgomery_taylor_on_critical_line`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/zeta23/Solution.lean#L121) |
| AF-Z16 | [`dirichlet_montgomery_taylor_simple_on_critical_line_mult`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/zeta23/Solution.lean#L128) |
| AF-Z17 | [`dirichlet_montgomery_taylor_distinct_mult`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/zeta23/Solution.lean#L135) |

## AF-Z18–AF-Z23. The zeros of the derivative of the completed zeta function

- **AF-Z18, location of all ξ′ zeros:** **Proof:** [`xiPrime_zeros_in_open_critical_strip`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/zeta23/Solution/XiPrime.lean#L13).

- **AF-Z19, positivity of the logarithmic derivative:** **Proof:** [`xiPrime_over_xi_re_pos`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/zeta23/Solution/XiPrime.lean#L18).

| ID | Lean proof declaration |
|---|---|
| AF-Z20 | [`xiPrime_simple_zeros_on_critical_line`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/zeta23/Solution/XiPrime.lean#L25) |
| AF-Z21 | [`xiPrime_simple_zeros_on_critical_line_cumulative`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/zeta23/Solution/XiPrime.lean#L32) |
| AF-Z22 | [`xiPrime_simple_zeros_on_critical_line_quartic`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/zeta23/Solution/XiPrime.lean#L40) |
| AF-Z23 | [`xiPrime_simple_zeros_on_critical_line_quartic_cumulative`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/zeta23/Solution/XiPrime.lean#L48) |

## AF-Z24. The rank–trace certificate and its sharpness

**Lean proofs:** [`rank_trace_mult_k`, `rank_trace_mult_k_le`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/zeta23/Zeta23/ZeroSide/RankTraceMult.lean); [`lemmaR_tight`, `lemmaR_tight'`, `lemmaR_tight_two`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/zeta23/Zeta23/ZeroSide/TightMult.lean), in namespaces `Zeta23.ZeroSide.RankTraceMult` and `Zeta23.ZeroSide.TightMult` respectively. The sharpness result is expressly highlighted beyond A–E in the project README.

## AF-Z25. Stability of a bandwidth-one certificate

**Lean proofs:** [`Zeta23.PairCeiling.ceiling_stability`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/zeta23/Zeta23/PairCeiling/Stability.lean), and [`Zeta23.PairCeiling.ceiling_signed`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/zeta23/Zeta23/PairCeiling/Signed.lean).

## AF-Z26. The 256-grid ceiling, with its explicit enclosure hypothesis

```lean
EnclOK LawN256.K S 0 LawN256.encl
```

**Lean proofs:** [`ceiling_law256`, `ceiling_law256_decimal`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/zeta23/Zeta23/PairCeiling/CeilingLaw256.lean), and [`ceiling_law256_signed`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/zeta23/Zeta23/PairCeiling/Signed.lean), all in namespace `Zeta23.PairCeiling`. The same file `Signed.lean` also gives the general near-CUE version: replace 256 by $N\ge1$, assume $\tau\ge0$, $|NS(j)-j|\le\tau$ for $1\le j<N$, $s_j=S(j)/N$, and $D(1)\ge0$ and $r(1)\ge0$; then the signed error coefficient is $1/(6N^2)+\tau/(2N)$, under the same validity and regularity hypotheses.
