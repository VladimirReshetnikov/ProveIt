import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Bounds.RootWeight

/-!
# Nested dyadic enclosures for reciprocal rational powers

At precision `K` the root weight gives the endpoints `w_K / 2^K` and
`(w_K + 1) / 2^K`. Refining by `r` bits places the new interval inside the
old one, as proved entirely with integer powers and inequalities.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.ConciseIPRA.PTm (succ)
open scoped Fm

variable {k : Nat} {Γ : List (Fm PTm k)}

private theorem rw_admissible_le (K a b n : PTm k) {x : PTm k}
    (hcap : Γ ⊢[PRAAx] le x (pw two K))
    (hx : Γ ⊢[PRAAx] le (pw x b * pw n a) (pw two (K * b))) :
    Γ ⊢[PRAAx] le x (rootWeight K a b n) := by
  let w := rootWeight K a b n
  refine .orE (lt_or_le w x) ?_ Prf.hyp0
  have h : (lt w x :: Γ) ⊢[PRAAx] lt w x := Prf.hyp0
  exact le_lt_absurd _ (le_trans (mul_le_mul_right (pw n a) (pw_le_pw b h)) hx.wk)
    (rw_spec_gt K a b n (lt_of_lt_of_le h hcap.wk))

private theorem rw_scale_test (K r b : PTm k) :
    Γ ⊢[PRAAx] pw two ((K + r) * b) ≐ pw (pw two r) b * pw two (K * b) :=
  (congrAp2 powF (by ipra_ring) (.eqRefl two)).eqTrans
    ((pw_add two (r * b) (K * b)).eqTrans (congrMul (pw_pow two r b).eqSymm (.eqRefl _)))

private theorem rw_scale_candidate (r x a b n : PTm k) :
    Γ ⊢[PRAAx] pw (pw two r * x) b * pw n a ≐ pw (pw two r) b * (pw x b * pw n a) :=
  (congrMul (pw_mul_bases _ _ _) (.eqRefl _)).eqTrans (mul_assoc _ _ _)

/-- The lower endpoint increases and the upper endpoint decreases when `r` bits are added. -/
theorem rw_precision_nested (K r a b n : PTm k) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx]
      le (pw two r * rootWeight K a b n) (rootWeight (K + r) a b n) ⋏
      lt (rootWeight (K + r) a b n) (pw two r * succ (rootWeight K a b n)) := by
  let S := pw two r
  let w := rootWeight K a b n
  let W := rootWeight (K + r) a b n
  have cap : Γ ⊢[PRAAx] pw two (K + r) ≐ S * pw two K :=
    (pw_add two K r).eqTrans (mul_comm _ _)
  have sPos : Γ ⊢[PRAAx] le one S := pw_one_le (le_succ_self one) r
  refine .andI (rw_admissible_le (K + r) a b n ?_ ?_) ?_
  · exact le_congr (.eqRefl _) cap.eqSymm (mul_le_mul_left S (rw_le K a b n))
  · exact le_congr (rw_scale_candidate r w a b n).eqSymm (rw_scale_test K r b).eqSymm
      (mul_le_mul_left (pw S b) (rw_spec_le K a b n hb))
  · refine .orE (lt_or_eq_of_le (rw_le K a b n)) ?_ ?_
    · have hw : (lt w (pw two K) :: Γ) ⊢[PRAAx] lt w (pw two K) := Prf.hyp0
      have bad := lt_congr (rw_scale_test K r b).eqSymm (rw_scale_candidate r (succ w) a b n).eqSymm
        (Order.mul_lt_mul_left (pw_one_le sPos.wk b) (rw_spec_gt K a b n hw))
      refine .orE (lt_or_le W (S * succ w)) Prf.hyp0 ?_
      have hwW : (le (S * succ w) W :: lt w (pw two K) :: Γ) ⊢[PRAAx] le (S * succ w) W := Prf.hyp0
      exact le_lt_absurd _ (le_trans (mul_le_mul_right (pw n a) (pw_le_pw b hwW))
        (rw_spec_le (K + r) a b n hb.wk.wk)) bad.wk
    · have hw : ((w ≐ pw two K) :: Γ) ⊢[PRAAx] w ≐ pw two K := Prf.hyp0
      have bound := le_congr (.eqRefl _) (cap.wk.eqTrans (congrMul (.eqRefl S) hw.eqSymm))
        (rw_le (K + r) a b n)
      exact lt_of_le_of_lt bound (Order.mul_lt_mul_left sPos.wk (Order.lt_succ_of_le (le_refl w)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
