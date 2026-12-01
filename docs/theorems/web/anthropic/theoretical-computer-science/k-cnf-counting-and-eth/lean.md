# A3. A subexponential algorithm for k-CNF counting: Lean

[Web catalog](../../../README.md) › [Anthropic](../../README.md) › [Theoretical computer science](../README.md) › [A3](README.md)

Natural-language statements: [`statements.md`](statements.md).

## AF-E01. Main Theorem — one uniform counting machine

**Lean proof:** [`MainResults.mainTheorem`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/eth/Solution.lean#L44), proving `MainResults.MainTheorem`. The machine is Mathlib's finite-program deterministic `Turing.FinTM2` model, with the additional finite-alphabet requirement made explicit.

## AF-E02. The Exponential Time Hypothesis is false, in the stated model

**Lean proof:** [`MainResults.ethIsFalse`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/eth/Solution.lean#L40), proving `MainResults.ETHIsFalse`. The repository expressly presents this as a theorem, not as a conditional result. Its [README](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/eth/README.md) and [statement file](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/eth/MainResults.lean) discuss the connection between the formal machine convention and usual ETH formulations.
