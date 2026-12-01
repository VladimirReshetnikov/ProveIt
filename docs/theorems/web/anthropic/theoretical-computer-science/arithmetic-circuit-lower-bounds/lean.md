# A4. Arithmetic circuit lower bounds and VP versus VNP: Lean

[Web catalog](../../../README.md) › [Anthropic](../../README.md) › [Theoretical computer science](../README.md) › [A4](README.md)

Natural-language statements: [`statements.md`](statements.md).

## AF-V01. Uniform lower bound over every characteristic

**Lean proof:** [`Solution.mainTheorem`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/vp-vnp/Solution.lean#L26), proving `Statement.MainTheorem`; underlying declaration `Paper.thm_allfields`.

## AF-V02. The same lower bound for approximating circuits

**Lean proof:** [`Solution.mainTheoremApprox`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/vp-vnp/Solution.lean#L39), proving `Statement.MainTheoremApprox`; underlying declaration `Paper.thm_approx`.

## AF-V03. VP is a proper subset of VNP over every field

**Lean proof:** [`Solution.separation`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/vp-vnp/Solution.lean#L34), proving `Statement.Separation`; underlying declaration `Paper.cor_allclasses`.

## AF-V04. VNP is not contained in the approximation closure of VP

**Lean proof:** [`Solution.separationClosure`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/vp-vnp/Solution.lean#L47), proving `Statement.SeparationClosure`; underlying declaration `Paper.thm_approx`.

## AF-V05. Real permanent — separately exposed special case

**Lean proof:** [`Solution.permanent_over_real`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/vp-vnp/Solution.lean#L51); underlying declaration `Paper.thm_main`.
