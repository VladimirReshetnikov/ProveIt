# Source provenance

Inspected through GitHub on December 2, 2026 (branch `main`). Blob IDs identify the content of the named files at inspection; they are not commit hashes.

| File in ProveIt | Inspected blob ID |
|---|---|
| `docs/theorems/README.md` | `41cf162efb52bcd1da054634aa3538b260762a34` |
| `docs/theorems/RESULTS.md` (initial excerpt inspected, not a complete audit) | `9e790c9fc6873c7d5533a4d90f9667a2d92dc672` |
| `docs/theorems/web/README.md` | `7c6887e3d6f9ab18c41c51a935a7d66ac425dd01` |
| `docs/theorems/web/hexagon_complexity_catalog.tex` | `ae5b0eff3dfa8c66ec0da52249b22a640444242e` |
| `docs/theorems/packages/theoretical-computer-science/asymptotic_sum_formula/IMPORTED_INPUT.md` | `865e21c6b69304f76ec3eb959a2cc038e9f12c7e` |
| `docs/theorems/packages/theoretical-computer-science/asymptotic_sum_formula/README.md` | `e28c0c9cb08a7fac5651e87661f94bc1ba0544a0` |
| `docs/theorems/packages/theoretical-computer-science/asymptotic_sum_formula/paper/paper.tex` | `7fab5eef0c437e5b5d4e0fdb051f63b4f440f40c` |

## Principal inputs

- [Root theorem catalog](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems)
- [Web theorem catalog](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/web)
- [OpenAI family 107 exact formalization scope](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/107-matrix-multiplication-with-exponent/lean.md), exact square and rectangular exponents for formal division-free programs, over every field.
- [OpenAI family 379.6](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/379.6-the-matrix-multiplication-exponent-is.md), exact square exponent, asymptotic rank, universal extremal spectral point.
- [Root asymptotic sum package](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/packages/theoretical-computer-science/asymptotic_sum_formula), Theorem 1.2 and Proposition A.1, especially the same-shape direct-sum specialization. The imported input note identifies OpenAI/math upstream snapshot `3344da59991ed94f9ba711217b29c1d760badfa6`.

## Related literature

- Baur and Strassen, *The complexity of partial derivatives*, TCS 22 (1983), 317–330. [DOI](https://doi.org/10.1016/0304-3975(83)90110-X). The paper here explicitly derives the derivative rank bound needed, rather than relying on an unspecified circuit model.
- Labahn, Neiger and Zhou, *Fast, deterministic computation of the Hermite normal form and determinant of a polynomial matrix*, Journal of Complexity 42 (2017), 44–71. [DOI](https://doi.org/10.1016/j.jco.2017.03.003). Prior full determinant upper bounds are not claimed as new.

## Scope

The package titles and web complexity catalog were screened, and the relevant input statement and repeated-sum theorem were inspected. The complete 2175-statement catalog was not independently audited. The targeted literature search did not establish priority; it checked the relationship with full polynomial-matrix determinant algorithms and classical differentiation arguments. The new proof is conditional on the accepted inputs. The verification code is independent of the exponent claims and uses deterministic seeded examples in five prime fields.
