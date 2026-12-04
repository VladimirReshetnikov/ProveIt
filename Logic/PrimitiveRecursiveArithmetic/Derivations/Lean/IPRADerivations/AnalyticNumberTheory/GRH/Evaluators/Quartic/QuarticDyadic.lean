import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.QuarticPrecision
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.PowerCleared

/-!
# A dyadic tail clock for the quartic evaluator

For a positive rational exponent `a/b`, the integer root weight at
`n ≥ 2^(b*t)` is bounded by `2^K / 2^t`, in cleared form. Together with
the fixed-cutoff precision estimate this bounds the normalized distance
between the tables at `(N, K)` and `(M, K+r)` by `4p/2^t + N/2^K`.
At `N = 2^(b*t)` and `K = b*t+t`, this is at most `(4p+1)/2^t`.
The estimates concern the actual finite evaluator at positive rational
real exponents. They supply the real-axis cutoff and precision control.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.PTm (num pred)
open AbsDiff (absd absd_add absd_congr absd_shift_eq)
open scoped Fm

variable {k : Nat} {Γ : List (Fm PTm k)}

/-- At `n ≥ 2^(b*t)`, the normalized root weight is at most `2^−t`. -/
theorem rw_dyadic_decay (K a b n t : PTm k) (ha : Γ ⊢[PRAAx] le one a)
    (hb : Γ ⊢[PRAAx] le one b) (hn : Γ ⊢[PRAAx] le (pw two (b * t)) n) :
    Γ ⊢[PRAAx] le (pw two t * rootWeight K a b n) (pw two K) := by
  let w := rootWeight K a b n
  let S := pw two t
  have small : Γ ⊢[PRAAx] le (pw S b) (pw n a) :=
    le_trans (le_congr ((pw_pow two t b).eqTrans (congrAp2 powF (mul_comm t b) (.eqRefl two))).eqSymm
      (.eqRefl n) hn) (le_base_pw ha)
  have test : Γ ⊢[PRAAx] le (pw (S * w) b) (pw (pw two K) b) :=
    le_congr ((pw_mul_bases S w b).eqTrans (mul_comm _ _)).eqSymm (pw_pow two K b).eqSymm
      (le_trans (mul_le_mul_left (pw w b) small) (rw_spec_le K a b n hb))
  have bs := Common.pos_of_one_le hb
  exact PowerCleared.pw_le_cancel (le_congr (congrAp2 powF bs (.eqRefl _)) (congrAp2 powF bs (.eqRefl _)) test)

private theorem crossed_triangle (a b c d e f : PTm k) :
    Γ ⊢[PRAAx] le (absd (a + f) (b + e)) (absd (a + d) (b + c) + absd (c + f) (d + e)) :=
  le_congr ((absd_congr (by ipra_ring) (by ipra_ring)).eqTrans (absd_shift_eq (a + f) (b + e) (c + d)))
    (.eqRefl _) (absd_add (a + d) (c + f) (b + c) (d + e))

/-- The Gaussian distance between values encoded by nonnegative coefficients obeys the triangle inequality. -/
theorem quartic_dist_triangle (u v w : Fin 4 → PTm k) :
    Γ ⊢[PRAAx] le (quarticDist u w) (quarticDist u v + quarticDist v w) :=
  le_congr (.eqRefl _) ((gauss_ring_assoc4 _ _ _ _).eqSymm.eqTrans (gauss_ring_swap _ _ _ _))
    (Common.add_le_add (crossed_triangle (u 0) (u 2) (v 0) (v 2) (w 0) (w 2))
      (crossed_triangle (u 1) (u 3) (v 1) (v 3) (w 1) (w 3)))

/-- The actual finer and longer table is close to the coarse table after clearing dyadic denominators. -/
theorem quartic_eval_dyadic {p m N M : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hpm : Γ ⊢[PRAAx] p ≐ qchP m) (hNM : Γ ⊢[PRAAx] le N M) (K r a b t : PTm k)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) (hN : Γ ⊢[PRAAx] le (pw two (b * t)) N) :
    Γ ⊢[PRAAx] le (pw two t * quarticDist (quarticTableValues rwG p m (pairT (K + r) (pairT a b)) M)
      (fun j => pw two r * quarticTableValues rwG p m (pairT K (pairT a b)) N j))
      (num 4 * p * pw two (K + r) + pw two t * (N * pred (pw two r))) := by
  let z := pairT (K + r) (pairT a b)
  let u := quarticTableValues rwG p m z M
  let v := quarticTableValues rwG p m z N
  let w := fun j => pw two r * quarticTableValues rwG p m (pairT K (pairT a b)) N j
  let T := pw two t
  let W := rootWeight (K + r) a b (succ N)
  let P := num 4 * p
  let E := N * pred (pw two r)
  have tail := quartic_eval_cauchy hp hpm hNM (K + r) a b
  have precise := quartic_eval_precision hp hpm N K r a b hb
  have bound : Γ ⊢[PRAAx] le (quarticDist u w) (P * W + E) :=
    le_trans (quartic_dist_triangle u v w) (Common.add_le_add tail precise)
  have decay := rw_dyadic_decay (K + r) a b (succ N) t ha hb (le_trans hN (le_succ_self N))
  exact le_trans (le_congr (.eqRefl _) (show Γ ⊢[PRAAx] T * (P * W + E) ≐ P * (T * W) + T * E by ipra_ring)
    (mul_le_mul_left T bound)) (add_le_add_right (T * E) (mul_le_mul_left P decay))

/-- At the indicated cutoff and precision, all longer and finer tables lie within `(4p+1) · 2^−t`. -/
theorem quartic_eval_dyadic_clock {p m M : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hpm : Γ ⊢[PRAAx] p ≐ qchP m) (a b t r : PTm k)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b)
    (hM : Γ ⊢[PRAAx] le (pw two (b * t)) M) :
    let N := pw two (b * t)
    let K := b * t + t
    Γ ⊢[PRAAx] le (pw two t * quarticDist (quarticTableValues rwG p m (pairT (K + r) (pairT a b)) M)
      (fun j => pw two r * quarticTableValues rwG p m (pairT K (pairT a b)) N j))
      ((num 4 * p + one) * pw two (K + r)) := by
  dsimp only
  let N := pw two (b * t)
  let K := b * t + t
  let S := pw two r
  let T := pw two t
  have scale : Γ ⊢[PRAAx] T * (N * S) ≐ pw two (K + r) :=
    (show Γ ⊢[PRAAx] T * (N * S) ≐ (N * T) * S by ipra_ring).eqTrans
      ((congrMul (pw_add two (b * t) t).eqSymm (.eqRefl S)).eqTrans (pw_add two K r).eqSymm)
  have pred_le : Γ ⊢[PRAAx] le (pred S) S :=
    le_congr (.eqRefl _) (Common.pos_of_one_le (pw_one_le (le_succ_self one) r)).eqSymm (le_succ_self _)
  have round : Γ ⊢[PRAAx] le (T * (N * pred S)) (pw two (K + r)) :=
    le_congr (.eqRefl _) scale (mul_le_mul_left T (mul_le_mul_left N pred_le))
  exact le_trans (quartic_eval_dyadic hp hpm hM K r a b t ha hb (le_refl N))
    (le_congr (.eqRefl _) (by ipra_ring) (add_le_add_left (num 4 * p * pw two (K + r)) round))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
