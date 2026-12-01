# OpenAI 260. Spacetime Penrose inequalities: enclosing area, charge, rotation, and anti-de Sitter extensions: Lean proofs and exact formalization scope

[Web catalog](../../../README.md) › [OpenAI](../../README.md) › [Mathematical physics](../README.md) › [260. Spacetime Penrose inequalities: enclosing area, charge, rotation, and anti-de Sitter extensions](README.md)

[Repository scope page](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/260.md).

The formalization replaces a three-dimensional Cha–Khuri–Sakovich hyperboloidal end by asymptotically flat ends while preserving each fixed compact interior, completeness, and the dominant energy condition. For strictly future-timelike initial-data charge, the ADM masses approach the invariant Bondi mass and the loss of enclosing area tends to zero.

The Comparator also includes canonical Schwarzschild equality examples at every positive mass, with $m_{\mathrm{Bondi}}=m$ and enclosing area $16\pi m^2$. The paper's general Bondi–Penrose inequality for possibly disconnected weakly trapped boundaries remains unformalized.

The implementation retains a conditional inequality for the connected marginal-boundary case, assuming the asymptotically flat exterior Penrose inequality. This supporting result is not selected as a substitute for the paper's main inequality.

| Formalized result / declaration | Lean statement | Lean proof source | Configuration |
|---|---|---|---|
| `OAI.CKSSourceExterior.area_controlled_end_replacement`<br>`OAI.CKSMain.schwarzschild_equality_examples` | [Area-controlled end replacement and Schwarzschild equality examples](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/CKSBondiPenrose.lean) | [`OAI.CKSSourceExterior.area_controlled_end_replacement`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/Relativity/CKS/ComparatorMain.lean); [`OAI.CKSMain.schwarzschild_equality_examples`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/Relativity/CKS/ComparatorMain.lean) | [Comparator](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/CKSBondiPenrose.json) |
