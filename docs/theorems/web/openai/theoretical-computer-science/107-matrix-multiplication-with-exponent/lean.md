# OpenAI 107. Matrix multiplication with exponent at most 9/4: Lean proofs and exact formalization scope

[Web catalog](../../../README.md) › [OpenAI](../../README.md) › [Theoretical computer science](../README.md) › [107. Matrix multiplication with exponent at most 9/4](README.md)

[Repository scope page](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/107.md).

Over every field $F$, the square matrix multiplication exponent is $\omega(F;1,1,1)=9/4$. The dual exponent, the supremum of $t\in[0,1]$ with $\omega(F;1,1,t)=2$, is $\alpha(F)=1/2$. The model counts additions, subtractions, and multiplications in division-free programs and requires formal polynomial identities even over finite fields.

Write the positive weights $a,b,c$ in decreasing order as $x\ge y\ge z>0$. Then

```math
\omega(F;a,b,c)=x+y+\frac{\left[\max\left(0,(x+y)z-xy\right)\right]^2}{4xyz}.
```

| Formalized result / declaration | Lean statement | Lean proof source | Configuration |
|---|---|---|---|
| `OAI.LinearAlgebra.SpectralBooks.square_exponent`<br>`OAI.LinearAlgebra.SpectralBooks.dual_exponent`<br>`OAI.LinearAlgebra.SpectralBooks.rectangular_exponent` | [Exact square exponent](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MatrixExponent.lean#L106-L107); [Exact dual exponent](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MatrixExponent.lean#L110-L118); [Exact rectangular exponent](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MatrixExponent.lean#L121-L131) | [`OAI.LinearAlgebra.SpectralBooks.square_exponent`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/SpectralBooks/ExactExponent.lean); [`OAI.LinearAlgebra.SpectralBooks.dual_exponent`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/SpectralBooks/ExactExponent.lean); [`OAI.LinearAlgebra.SpectralBooks.rectangular_exponent`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/SpectralBooks/ExactExponent.lean) | [Comparator](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MatrixExponent.json) |

**Additional manifest mapping.** Additional earlier all-field matrix-multiplication upper-bound formalization, explicitly listed in formalization.yaml; it is not linked by the current family-107 scope-page table.

- [`OAI.MatrixAllFields.MatrixMultiplication.AllFieldMain.omega_lt_source_constant`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/MatrixFields/Conclusions/AllFieldsBound.lean); [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MatrixFields.json).
