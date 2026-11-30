# GRH formalization ledger

This ledger tracks the Lean formalization, inside this library, of the iPRA proof of
Dirichlet GRH planned in the research report
[`Analysis/GeneralizedRiemannHypothesis/docs/ipra_translation`](../../../Analysis/GeneralizedRiemannHypothesis/docs/ipra_translation/)
(`report.tex`, with the obligation table `provenance/obligations.tsv`). The target is the
closed judgment

    Prf PRAAx [] RiemannIPRA.GRH

for the literal sentence `RiemannIPRA.GRH` of
[`AnalyticNumberTheory/Riemann/Hypotheses`](Lean/IPRADerivations/AnalyticNumberTheory/Riemann/Hypotheses.lean).
That sentence states that for all `d₀, t` the compiled excess `excess(d₀, 0, 0, 1, t)` is zero.
With `m = d₀ + 1`, `n = t + 100`, `A_m(y)` the compiled prime product and `b` the binary
logarithm, this says that `|b(A_m(2n)) − 2 b(A_m(n))|² ≤ n A²` for the compiled allowance `A`.

The modules live in
[`Lean/IPRADerivations/AnalyticNumberTheory/GRH`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/),
namespace `LeanProofs.IPRA.AnalyticNumberTheory.GRH`. They reuse `Core` and `Foundations`
wherever a statement already exists there. The standalone files under the report's
`formal/lean/` were checked against a `Std`-only reconstruction of the library. Here they are
replaced by modules checked against the library itself.

**Checked** means an ordinary `Prf PRAAx` derivation (or a Lean theorem about such
derivations) with the axiom report `propext`, `Classical.choice`, `Quot.sound`.
**Open** means that no derivation exists yet. The obligation identifiers are those of the report.

## Modules

| Module | Content |
|---|---|
| [`GRH/ExcessReading`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/ExcessReading.lean) | `readExcess`: in any context and for arbitrary terms `d, t`, the compiled symbol `excess(d, 0, 0, 1, t)` equals `D·D ∸ n·(A·A)` as an object equation. Here `D = (a ∸ 2b) + (2b ∸ a)`, `a = b(A_m(2n))`, `b = b(A_m(n))`, and the `logProduct` and `allowance` calls stay atoms. The reading lemmas `readAdd`, `readMul`, `readSub`, `readSquare`, `readCall3`, `readCall5`, `readNumeral` identify the packet compiler's `addR`, `mulR`, `subR`, `powR` with the library's `+`, `*`, `∸` and squaring. |
| [`GRH/SignedEndpoint`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/SignedEndpoint.lean) | `forwardBound` (`a ≤ 2b + hA`) and `backwardBound` (`2b ≤ a + hA`), with `h = isqrt n`, as open formulas in the two binders. `grh_of_signed_bounds` derives the closed judgment from their empty-context derivations; `grh_of_classical_signed_bounds` does the same from classical-PRA derivations. `grh_of_classical` is the F1 adapter, and `trN_GRH` shows the sentence is its own negative translation. `excess_zero_of_gap` is the object arithmetic in any context. The proofs use `AbsDiff.absd_le`, `Pairing.sq_le_sq`, `Pairing.isqrt_le`, `NegativeTranslation.proof_translation` and `qf_conservative`. |

## Obligations

| Id | Required output | Lean status |
|---|---|---|
| F0 | The arithmetic formula and closed sequent | **Checked.** The sentence is the library's `RiemannIPRA.GRH`. `readExcess` reads its matrix inside iPRA. |
| F1 | Classical PRA to iPRA adapter | **Checked.** `grh_of_classical`, and `grh_of_classical_signed_bounds` for the two quantifier-free premises. |
| E1 | The two signed integer inequalities at `n` and `2n` give the sentence | **Checked as an endpoint.** `grh_of_signed_bounds`; the floor square root is the library's `isqrt`. The two premises are open. |
| F2 | Factor count equals the exponent gcd; character identity | **Open.** The compiled `rootDegree` at `(H, u, v) = (0, 0, 1)` computes `deg gcd(X^m − 1, X^{p^k} − X)` over `F_p`. Its reading needs unique factorization in `F_p[X]` and a reading of the packet's bounded aggregates (`sumTo`, `prodTo`, `maxTo`, `logCode`) inside iPRA. That reading is also needed for the trivial range `m > n` (report, `tgt:trivial-bound`). |
| F3 | Ordinary split primes imply the literal sentence | Not needed on the direct route. |
| E0 | One-sided contour bound for the character sums | **Open** (paper proof in the report). |
| Z0–Z4 | Evaluator, margin at `s = 1`, auxiliary prime, zero-free rectangles, disk equation | **Open** (paper proofs; Z4 is optional). |
| S0–S2 | Admissible scales, central comparison, eventual one-sided prime bound | **Open** (paper proofs; the S2 bound is open in the report itself). |
| A, B, C0–C2 | Theta-lift inputs: columns, translates, projection, twists, heights | **Open** (partly proved on paper; the common determinant estimate is open in the report itself). |
| F4 | Closed proof in a PRA-conservative system | **Open.** |
| F5 | `Prf PRAAx [] RiemannIPRA.GRH` | **Open.** It follows from F4 through `grh_of_classical_signed_bounds` once the two signed premises are derived. |

## Next steps

1. Read the packet's bounded aggregates and `logCode` inside iPRA: `prodTo`, `sumTo` and
   `maxTo` as the library's bounded products, sums and maxima, and `logCode x` as the floor
   binary logarithm (`2^{b(x)} ≤ x < 2^{b(x)+1}` for `x ≥ 1`). Both are needed for every later
   step about the literal terms.
2. Conditional trivial range: from `rootDegree ≤ m`, derive both signed bounds when `m > n`.
3. F2: the finite-field factor count, using the library's polynomial modules.
