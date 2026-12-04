import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.LogElementary

/-!
# `log 2 ≤ 1` for the harmonic logarithm (`pnt_ipra_constructive_2026-11-14`, towards `con:global`)

Packet: `analytic-number-theory/pnt_ipra_constructive_2026-11-14`. The global bound `con:global` (`|r(t)| ≤ 4`)
rests on Chebyshev's `ψ(x) ≤ 4x log 2 ≤ 4x`; `ChebyshevBounds.lcmu_upper` gives the integer form
`lcm(1, …, x) ≤ 2^{4x}`, and "the passage to real logarithms … is not formalized". For the packet's rational
logarithm `λ_M(a/b) = H_{Ma} − H_{Mb}` (with `H_m = S(m, F)/F`) the passage needs `log 2 ≤ 1`:

* `S_double`: `S(2K) ≤ S(K) + F`, i.e. `λ_K(2) = H_{2K} − H_K ≤ 1` at every mesh — from
  the common tail estimate in `HarmonicUpper`;
* `S_pow2`: `S(M 2^m) ≤ S(M) + m F`, i.e. `λ_M(2^m) ≤ m` — the scaled dyadic bound in `HarmonicUpper`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.HarmonicLogPow2

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `λ_K(2) ≤ 1`: `S(2K) ≤ S(K) + F`. -/
theorem S_double (K F : PTm n) : Γ ⊢[PRAAx] le (S (K + K) F) (S K F + F) :=
  HarmonicUpper.double_upper K F

/-- `λ_M(2^m) ≤ m`: `S(M 2^m) ≤ S(M) + m F`. -/
theorem S_pow2 (M F m : PTm n) : Γ ⊢[PRAAx] le (S (M * pw two m) F) (S M F + m * F) :=
  HarmonicUpper.scaled_dyadic M F m

end LeanProofs.IPRA.AnalyticNumberTheory.HarmonicLogPow2
