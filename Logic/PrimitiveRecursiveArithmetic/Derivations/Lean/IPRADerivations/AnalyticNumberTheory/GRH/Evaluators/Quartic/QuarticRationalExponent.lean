import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.QuarticCauchyName
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Bounds.RootWeightRational

/-!
# Rational-exponent compatibility for the actual quartic Cauchy name

Equivalent positive fractions produce equal normalized tables on the
same finite grid. Their Cauchy samplers may select different grids because
the cutoff depends on the denominator. Comparing both samples to one
common longer, finer table gives the independent-precision Euclidean bound.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticCauchyName

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)

variable {k : Nat} {Γ : List (Fm PTm k)}

private theorem series_exponent_congr (C : PTm 2) (N K p m : PTm k) {a b c d : PTm k}
    (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one d) (h : Γ ⊢[PRAAx] a * d ≐ c * b) :
    Γ ⊢[PRAAx] ap2 (sumF (tabSerB rwG C)) N (pairT p (pairT (pairT K (pairT a b)) m)) ≐
      ap2 (sumF (tabSerB rwG C)) N (pairT p (pairT (pairT K (pairT c d)) m)) := by
  refine sum_congr_bounded (tabSerB rwG C) (tabSerB rwG C) _ _ N (.allI (.impI ?_))
  simp only [shift_pairT]
  let sh (x : PTm k) := Syn.shift x
  let Δ := lt (var 0) (sh N) :: Γ.map Fm.shift
  let i : PTm (k + 1) := var 0
  let u := pairT (sh K) (pairT (sh a) (sh b))
  let v := pairT (sh K) (pairT (sh c) (sh d))
  have hs : Γ.map Fm.shift ⊢[PRAAx] sh a * sh d ≐ sh c * sh b := by
    simpa only [Fm.shift, Fm.subst_eq, Syn.shift, PTm.subst_mul, sh] using h.shift
  have weights : Δ ⊢[PRAAx] inst2 rwG (succ i) u ≐ inst2 rwG (succ i) v :=
    (rwG_at (sh K) (sh a) (sh b) (succ i)).eqTrans
      ((rw_equivalent_exponents (sh K) (succ i) (Order.shift_one_le hb).wk (Order.shift_one_le hd).wk hs.wk).eqTrans
        (rwG_at (sh K) (sh c) (sh d) (succ i)).eqSymm)
  exact (et_ser_at rwG C i (sh p) u (sh m)).eqTrans
    ((congrMul (congrMul (.eqRefl _) weights) (.eqRefl _)).eqTrans (et_ser_at rwG C i (sh p) v (sh m)).eqSymm)

/-- On the same finite grid, the normalized value depends only on the rational exponent. -/
theorem tableValue_exponent_congr (N K p m : PTm k) {a b c d : PTm k}
    (hp : Γ ⊢[PRAAx] le one p) (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one d)
    (h : Γ ⊢[PRAAx] a * d ≐ c * b) :
    Γ ⊢[PRAAx] tableValue N K p m a b ≐ tableValue N K p m c d := by
  have e (j : Fin 4) : Γ ⊢[PRAAx] quarticTableValues rwG p m (pairT K (pairT a b)) N j ≐
      quarticTableValues rwG p m (pairT K (pairT c d)) N j :=
    (tab_eval_pos rwG (quarticClass j) (quarticClass (j + 2)) hp).eqTrans
      ((series_exponent_congr (quarticClass j) N K p m hb hd h).eqTrans
        (tab_eval_pos rwG (quarticClass j) (quarticClass (j + 2)) hp).eqSymm)
  exact GaussianRationalHorner.ofGaussian_congr
    (congrPairT (congrPairT (e 0) (e 2)) (congrPairT (e 1) (e 3))) (.eqRefl _)

/-- Two calls to the PR sampler at independently requested precisions give equivalent observations. -/
theorem equivalent_exponent_at (s t : PTm k) {p m a b c d : PTm k}
    (hp : Γ ⊢[PRAAx] Primes.prime p) (hm : Γ ⊢[PRAAx] p ≐ qchP m)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b)
    (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d)
    (h : Γ ⊢[PRAAx] a * d ≐ c * b) :
    Γ ⊢[PRAAx] distanceBounded (ap2 nameF s (data p m a b)) (ap2 nameF t (data p m c d))
      (pw two s + pw two t) (pw two s * pw two t) := by
  let Nₛ := pw two (b * clock p s)
  let Nₜ := pw two (d * clock p t)
  let Kₛ := b * clock p s + clock p s
  let Kₜ := d * clock p t + clock p t
  let N := Nₛ + Nₜ
  let K := Kₛ + Kₜ
  have h₁ := later_table s a b Kₜ N hp hm ha hb (le_add_right Nₛ Nₜ)
  have h₂ := later_table t c d Kₛ N hp hm hc hd (le_add_left Nₜ Nₛ)
  have common : Γ ⊢[PRAAx] tableValue N (Kₜ + Kₛ) p m c d ≐ tableValue N K p m a b :=
    (tableValue_precision_congr N p m c d (add_comm Kₜ Kₛ)).eqTrans
      (tableValue_exponent_congr N K p m (rcc_prime_one_le hp) hb hd h).eqSymm
  have hs := pw_one_le (Γ := Γ) (le_succ_self one) s
  have ht := pw_one_le (Γ := Γ) (le_succ_self one) t
  have triangle := GaussianReconstructionRoots.distance_triangle _ _ _ _ _ _ _ hs ht
    (distance_symmetric _ _ _ _ hs h₁) (distance_congr common (.eqRefl _) (.eqRefl _) (.eqRefl _) h₂)
  exact distance_congr (sample_at s p m a b).eqSymm (sample_at t p m c d).eqSymm
    ((congrAdd (one_mul _) (one_mul _)).eqTrans (add_comm _ _)) (.eqRefl _) triangle

/-- Equivalent presentations of a positive rational exponent define the same Gaussian Cauchy value. -/
theorem equivalent_exponent {p m a b c d : PTm k}
    (hp : Γ ⊢[PRAAx] Primes.prime p) (hm : Γ ⊢[PRAAx] p ≐ qchP m)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b)
    (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d)
    (h : Γ ⊢[PRAAx] a * d ≐ c * b) :
    Γ ⊢[PRAAx] Fm.all (Fm.all (distanceBounded
      (ap2 nameF (var 1) (Syn.shift (Syn.shift (data p m a b))))
      (ap2 nameF (var 0) (Syn.shift (Syn.shift (data p m c d))))
      (pw two (var 1) + pw two (var 0)) (pw two (var 1) * pw two (var 0)))) := by
  let sh (u : PTm k) := Syn.shift (Syn.shift u)
  let Δ := (Γ.map Fm.shift).map Fm.shift
  have hs : Δ ⊢[PRAAx] sh a * sh d ≐ sh c * sh b := by
    simpa only [Δ, Fm.shift, Fm.subst_eq, Syn.shift, PTm.subst_mul, sh] using h.shift.shift
  have prime : Δ ⊢[PRAAx] Primes.prime (sh p) := Fermat.prime_shift (Fermat.prime_shift hp)
  have quarter : Δ ⊢[PRAAx] sh p ≐ qchP (sh m) := qch_shift_pm (qch_shift_pm hm)
  have pos {u : PTm k} (hu : Γ ⊢[PRAAx] le one u) : Δ ⊢[PRAAx] le one (sh u) :=
    Order.shift_one_le (Order.shift_one_le hu)
  refine .allI (.allI ?_)
  simpa only [Δ, Syn.shift, sh, subst_data] using
    equivalent_exponent_at (var 1) (var 0) prime quarter (pos ha) (pos hb) (pos hc) (pos hd) hs

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticCauchyName
