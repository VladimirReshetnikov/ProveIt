import IPRADerivations.AnalyticNumberTheory.GRH.GroupAlgebraEval

/-!
# GRH in iPRA, step 68: the scaled group inequality and the residual test

`GRH/GroupAlgebraEval.ga_certificate` proves `1 ≤ |Û(χ)| · ‖V‖₁ + ‖e − U ∗ V‖₁` for integer vectors
`U, V`. Certificates have rational entries; clearing denominators (`U' = a U`, `V' = b V` integer)
replaces the unit `e` by `c · e` with `c = a b`, and `e − U ∗ V` becomes `(a b)⁻¹ (c · e − U' ∗ V')`.
Proposition `thm:cert` of the translation report (chapter `disks`) then applies the residual test
`‖e − U ∗ V‖₁ + ‖V‖₁ (ε + D_q r + η) ≤ 1` to get `|Û(χ)| ≥ ε + D_q r + η`. This module proves both steps
over the naturals, for every real character (the shared hypotheses `hmP`, `hmM`, `hb`, `h1P`, `h1M` of
`GRH/GroupAlgebraEval`, verbatim).

**The scaled difference.** For a natural term `c` and a signed element `X = (X⁺, X⁻)` with parameter `w`,
`c · e − X = (c · e + X⁻, X⁺)`: the positive part is the body `gaSubScPB X⁻`, the negative part is
`GRH/GroupAlgebraSigned.gaSubNB X⁺` unchanged. Both are read at the parameter `⟨⟨c, q⟩, w⟩`: the first
component `⟨c, q⟩` carries the scale and the modulus of the unit (`c · e(i)` is the body
`Foundations/EigenvalueBound.mB gaIdB` read at `⟨c, q⟩`), the second is `X`'s parameter, as in
`gaSubPB`'s packing `⟨q, w⟩` (`ga_subsc_pos_at`: `(c · e − X)⁺(i) = c · e(i) + X⁻(i)`).

**Results.**

1. `gev_c_le`: `c ≤ |P − M| + |(c + M) − P|` for all naturals (generalizes `gev_one_le`);
2. `cert_test`: for naturals, `c ≤ Un · Vn + R`, `1 ≤ Vn` and the residual test `D R + Vn E ≤ D c` give
   `E ≤ D · Un` (pure inequality reasoning: `Vn E ≤ D c − D R ≤ D Un Vn`, then cancel `Vn`);
3. `ga_eval_subsc_pos`, `ga_eval_subsc_neg`: `evP(c · e − X) = c + evM X`, `evM(c · e − X) = evP X`
   (the unit part is `c` times the unit part of `ga_eval_unit_*`, by `EigenvalueBound.sum_scale`);
4. `ga_certificate_scaled`: with `X = U ∗ V`, `c ≤ |evP U − evM U| · ‖V‖₁ + ‖c · e − X‖₁` for every
   natural term `c`, the proof of `ga_certificate` with the unit scaled;
5. `ga_cert_test`: 4 and 2 combined. Under the hypotheses of `ga_certificate`, `1 ≤ ‖V‖₁` and the residual
   test `D · ‖c · e − U ∗ V‖₁ + ‖V‖₁ · E ≤ D · c`, `E ≤ D · |evP U − evM U|`: finite sums and one
   inequality give a lower bound on `|Û(χ)|` at every real character satisfying the hypotheses. (No
   hypothesis `1 ≤ D` is needed.)
-/

set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.AbsDiff (absd absd_le absd_sum absd_scale adB inst2_adB)
open scoped Fm
open scoped LeanProofs.IPRA.Atoms
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num pred)
open LeanProofs.ConciseIPRA.Syn (var)

variable {k : Nat} {Γ : List (Fm PTm k)}

/-! ## Target 3: `c ≤ |P − M| + |(c + M) − P|` -/

/-- `c ≤ |P − M| + |(c + M) − P|` for all naturals `c, P, M` (`gev_one_le` is `c = 1`). -/
theorem gev_c_le (c P M : PTm k) : Γ ⊢[PRAAx] le c (absd P M + absd (c + M) P) := by
  have h₁ := AbsDiff.le_absd_l (Γ := Γ) (c + M) P
  have h₂ := AbsDiff.le_absd_l (Γ := Γ) P M
  ipra_le sl h₁ + sl h₂

/-! ## Target 5: the residual test -/

/-- The arithmetic of `thm:cert`: if `c ≤ Un · Vn + R` (the scaled group inequality), `1 ≤ Vn` and the
residual test `D R + Vn E ≤ D c` holds, then `E ≤ D · Un`. -/
theorem cert_test {D R Vn Un E c : PTm k} (hV : Γ ⊢[PRAAx] le (succ zero) Vn)
    (hc : Γ ⊢[PRAAx] le c (Un * Vn + R)) (hT : Γ ⊢[PRAAx] le (D * R + Vn * E) (D * c)) :
    Γ ⊢[PRAAx] le E (D * Un) := by
  have h₁ : Γ ⊢[PRAAx] le (D * c) (D * (Un * Vn + R)) := mul_le_mul_left D hc
  have h₂ : Γ ⊢[PRAAx] le (Vn * E) (Vn * (D * Un)) := by
    ipra_le sl hT + sl h₁
  exact Common.mul_cancel_le (c := Vn) hV h₂

/-! ## Target 1: the body of `c · e − X` -/

/-- The positive part `c · e + X⁻` of `c · e − X`, read at `⟨⟨c, q⟩, w⟩`: `c · e` reads `⟨c, q⟩`
(`EigenvalueBound.mB gaIdB`), `X⁻` reads `w`. The negative part is `gaSubNB X⁺`, read at the same
parameter. -/
def gaSubScPB (xm : PTm 2) : PTm 2 :=
  addBody (FactorialLambda.fB (Foundations.EigenvalueBound.mB gaIdB)) (FactorialLambda.sB xm)

theorem inst2_gaSubScPB (xm : PTm 2) (i z : PTm k) :
    inst2 (gaSubScPB xm) i z =
      inst2 (Foundations.EigenvalueBound.mB gaIdB) i (fstT z) + inst2 xm i (sndT z) := by
  rw [gaSubScPB, inst2_addBody, FactorialLambda.inst2_fB, FactorialLambda.inst2_sB]

/-- `(c · e − X)⁺(i) = c · e(i) + X⁻(i)` at `⟨⟨c, q⟩, w⟩`. -/
theorem ga_subsc_pos_at (xm : PTm 2) (i c q w : PTm k) :
    Γ ⊢[PRAAx] inst2 (gaSubScPB xm) i (pairT (pairT c q) w) ≐ c * inst2 gaIdB i q + inst2 xm i w := by
  rw [inst2_gaSubScPB]
  exact congrAdd
    ((congrInst2 (Foundations.EigenvalueBound.mB gaIdB) (.eqRefl _) (fst_pair _ _)).eqTrans
      (Foundations.EigenvalueBound.mB_at gaIdB i c q))
    (congrInst2 xm (.eqRefl _) (snd_pair _ _))

/-! ## Target 2: evaluating `c · e − X` -/

theorem gct_ring_sub (C E M P X Q : PTm k) :
    Γ ⊢[PRAAx] (C * E + M) * P + X * Q ≐ C * (E * P) + (X * Q + M * P) := by ipra_ring

/-- One term of an evaluation of `c · e − X`: `(c e + X⁻) P + X⁺ Q = c (e P) + (X⁺ Q + X⁻ P)`, the first
summand as the body `mB (e · P)` read at `⟨c, ⟨q, t⟩⟩`. -/
theorem gct_subsc_term (xp xm P Q : PTm 2) (i c q w t : PTm k) :
    Γ ⊢[PRAAx] inst2 (addBody (gaEvB (gaSubScPB xm) P) (gaEvB (gaSubNB xp) Q)) i
        (pairT (pairT (pairT c q) w) t) ≐
      inst2 (Foundations.EigenvalueBound.mB (gaEvB gaIdB P)) i (pairT c (pairT q t)) +
        inst2 (addBody (gaEvB xp Q) (gaEvB xm P)) i (pairT w t) := by
  rw [inst2_addBody, inst2_addBody]
  have hL := congrAdd (Γ := Γ)
    ((gev_ev_at (gaSubScPB xm) P i (pairT (pairT c q) w) t).eqTrans
      (congrMul (ga_subsc_pos_at xm i c q w) (.eqRefl _)))
    ((gev_ev_at (gaSubNB xp) Q i (pairT (pairT c q) w) t).eqTrans
      (congrMul (ga_sub_neg_at xp i (pairT c q) w) (.eqRefl _)))
  have hR := congrAdd (Γ := Γ)
    ((Foundations.EigenvalueBound.mB_at (gaEvB gaIdB P) i c (pairT q t)).eqTrans
      (congrMul (.eqRefl _) (gev_ev_at gaIdB P i q t)))
    (congrAdd (gev_ev_at xp Q i w t) (gev_ev_at xm P i w t))
  exact hL.eqTrans ((gct_ring_sub _ _ _ _ _ _).eqTrans hR.eqSymm)

private theorem ga_eval_subsc (xp xm χp χm : PTm 2) {c q w t K : PTm k}
    (hq : Γ ⊢[PRAAx] le (succ zero) q)
    (hunit : Γ ⊢[PRAAx] inst2 χp (rem (succ zero) q) t ≐ K) :
    Γ ⊢[PRAAx] evP (gaSubScPB xm) (gaSubNB xp) χp χm q (pairT (pairT c q) w) t ≐
      c * K + evM xp xm χp χm q w t := by
  let unitBody := gaEvB gaIdB χp
  refine (FactorialLambda.sum_add2 (Foundations.EigenvalueBound.mB unitBody) (gaEvMB xp xm χp χm)
    (gaEvPB (gaSubScPB xm) (gaSubNB xp) χp χm)
    (x := pairT c (pairT q t)) (x' := pairT w t) (.allI (.impI ?_))).eqTrans ?_
  · simp only [shift_pairT]
    exact gct_subsc_term xp xm χp χm (var 0) (Syn.shift c) (Syn.shift q) (Syn.shift w) (Syn.shift t)
  · exact congrAdd
      ((Foundations.EigenvalueBound.sum_scale unitBody q c (pairT q t)).eqTrans
        (congrMul (.eqRefl c) (gev_unit_mass χp hq hunit))) (.eqRefl _)

/-- Target 2, positive part: `evP(c · e − X) = c + evM X`, for `X = (X⁺, X⁻)` with parameter `w`. -/
theorem ga_eval_subsc_pos (xp xm χp χm : PTm 2) {c q w t : PTm k} (hq : Γ ⊢[PRAAx] le (succ zero) q)
    (h1P : Γ ⊢[PRAAx] inst2 χp (rem (succ zero) q) t ≐ succ zero) :
    Γ ⊢[PRAAx] evP (gaSubScPB xm) (gaSubNB xp) χp χm q (pairT (pairT c q) w) t ≐
      c + evM xp xm χp χm q w t :=
  (ga_eval_subsc xp xm χp χm hq h1P).eqTrans (congrAdd (Common.mul_one_right c) (.eqRefl _))

/-- Target 2, negative part: `evM(c · e − X) = evP X`. -/
theorem ga_eval_subsc_neg (xp xm χp χm : PTm 2) {c q w t : PTm k} (hq : Γ ⊢[PRAAx] le (succ zero) q)
    (h1M : Γ ⊢[PRAAx] inst2 χm (rem (succ zero) q) t ≐ zero) :
    Γ ⊢[PRAAx] evM (gaSubScPB xm) (gaSubNB xp) χp χm q (pairT (pairT c q) w) t ≐ evP xp xm χp χm q w t :=
  (ga_eval_subsc xp xm χm χp hq h1M).eqTrans (add_eq_of_left_zero (mul_zero c))

/-! ## Target 4: the scaled group certificate inequality -/

/-- Target 4: with `X = U ∗ V` the signed product and any natural term `c`,
`c ≤ |evP U − evM U| · ‖V‖₁ + ‖c · e − X‖₁`; `c · e − X` is `(gaSubScPB X⁻, gaSubNB X⁺)` read at
`⟨⟨c, q⟩, gaPar q u v⟩`. `ga_certificate` is the case `c = 1` up to the packing of the parameter. -/
theorem ga_certificate_scaled (up um vp vm χp χm : PTm 2) (c : PTm k) {q u v t : PTm k}
    (hq : Γ ⊢[PRAAx] le (succ zero) q)
    (hmP : Γ ⊢[PRAAx] Fm.all (Fm.all (lt (var 1) (Syn.shift (Syn.shift q)) ⟶
      (lt (var 0) (Syn.shift (Syn.shift q)) ⟶
        (inst2 χp (rem (var 1 * var 0) (Syn.shift (Syn.shift q))) (Syn.shift (Syn.shift t)) ≐
          inst2 χp (var 1) (Syn.shift (Syn.shift t)) * inst2 χp (var 0) (Syn.shift (Syn.shift t)) +
          inst2 χm (var 1) (Syn.shift (Syn.shift t)) * inst2 χm (var 0) (Syn.shift (Syn.shift t)))))))
    (hmM : Γ ⊢[PRAAx] Fm.all (Fm.all (lt (var 1) (Syn.shift (Syn.shift q)) ⟶
      (lt (var 0) (Syn.shift (Syn.shift q)) ⟶
        (inst2 χm (rem (var 1 * var 0) (Syn.shift (Syn.shift q))) (Syn.shift (Syn.shift t)) ≐
          inst2 χp (var 1) (Syn.shift (Syn.shift t)) * inst2 χm (var 0) (Syn.shift (Syn.shift t)) +
          inst2 χm (var 1) (Syn.shift (Syn.shift t)) * inst2 χp (var 0) (Syn.shift (Syn.shift t)))))))
    (hb : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶
      le (inst2 χp (var 0) (Syn.shift t) + inst2 χm (var 0) (Syn.shift t)) (succ zero)))
    (h1P : Γ ⊢[PRAAx] inst2 χp (rem (succ zero) q) t ≐ succ zero)
    (h1M : Γ ⊢[PRAAx] inst2 χm (rem (succ zero) q) t ≐ zero) :
    Γ ⊢[PRAAx] le c
      (absd (evP up um χp χm q u t) (evM up um χp χm q u t) * gaNorm vp vm q v +
        gaNorm (gaSubScPB (gaSNegB up um vp vm)) (gaSubNB (gaSPosB up um vp vm)) q
          (pairT (pairT c q) (gaPar q u v))) := by
  let xp := gaSPosB up um vp vm
  let xm := gaSNegB up um vp vm
  let productParam := gaPar q u v
  let residualParam := pairT (pairT c q) productParam
  have hP := ga_eval_subsc_pos xp xm χp χm (c := c) (w := productParam) hq h1P
  have hM := ga_eval_subsc_neg xp xm χp χm (c := c) (w := productParam) hq h1M
  have hR := le_congr (ga_absd_congr hP hM) (.eqRefl _)
    (ga_eval_le_norm (gaSubScPB xm) (gaSubNB xp) χp χm (u := residualParam) hb)
  have hV := ga_eval_le_norm vp vm χp χm (u := v) hb
  refine le_trans (gev_c_le c _ _) (Common.add_le_add (le_trans ?_ (mul_le_mul_left _ hV)) hR)
  refine le_congr
    (ga_absd_congr (ga_eval_mul_pos up um vp vm χp χm (u := u) (v := v) hq hmP hmM)
      (ga_eval_mul_neg up um vp vm χp χm (u := u) (v := v) hq hmP hmM)).eqSymm (.eqRefl _) ?_
  exact absd_mul_le _ _ _ _

/-! ## Target 6: the verifier's statement -/

/-- Target 6 (`thm:cert`, real characters, cleared denominators): under the hypotheses of
`ga_certificate`, if `‖V‖₁ ≥ 1` and the residual test `D · ‖c · e − U ∗ V‖₁ + ‖V‖₁ · E ≤ D · c` holds,
then `E ≤ D · |evP U − evM U|`. -/
theorem ga_cert_test (up um vp vm χp χm : PTm 2) (c D E : PTm k) {q u v t : PTm k}
    (hq : Γ ⊢[PRAAx] le (succ zero) q)
    (hmP : Γ ⊢[PRAAx] Fm.all (Fm.all (lt (var 1) (Syn.shift (Syn.shift q)) ⟶
      (lt (var 0) (Syn.shift (Syn.shift q)) ⟶
        (inst2 χp (rem (var 1 * var 0) (Syn.shift (Syn.shift q))) (Syn.shift (Syn.shift t)) ≐
          inst2 χp (var 1) (Syn.shift (Syn.shift t)) * inst2 χp (var 0) (Syn.shift (Syn.shift t)) +
          inst2 χm (var 1) (Syn.shift (Syn.shift t)) * inst2 χm (var 0) (Syn.shift (Syn.shift t)))))))
    (hmM : Γ ⊢[PRAAx] Fm.all (Fm.all (lt (var 1) (Syn.shift (Syn.shift q)) ⟶
      (lt (var 0) (Syn.shift (Syn.shift q)) ⟶
        (inst2 χm (rem (var 1 * var 0) (Syn.shift (Syn.shift q))) (Syn.shift (Syn.shift t)) ≐
          inst2 χp (var 1) (Syn.shift (Syn.shift t)) * inst2 χm (var 0) (Syn.shift (Syn.shift t)) +
          inst2 χm (var 1) (Syn.shift (Syn.shift t)) * inst2 χp (var 0) (Syn.shift (Syn.shift t)))))))
    (hb : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶
      le (inst2 χp (var 0) (Syn.shift t) + inst2 χm (var 0) (Syn.shift t)) (succ zero)))
    (h1P : Γ ⊢[PRAAx] inst2 χp (rem (succ zero) q) t ≐ succ zero)
    (h1M : Γ ⊢[PRAAx] inst2 χm (rem (succ zero) q) t ≐ zero)
    (hV : Γ ⊢[PRAAx] le (succ zero) (gaNorm vp vm q v))
    (hT : Γ ⊢[PRAAx] le
      (D * gaNorm (gaSubScPB (gaSNegB up um vp vm)) (gaSubNB (gaSPosB up um vp vm)) q
          (pairT (pairT c q) (gaPar q u v)) +
        gaNorm vp vm q v * E)
      (D * c)) :
    Γ ⊢[PRAAx] le E (D * absd (evP up um χp χm q u t) (evM up um χp χm q u t)) :=
  cert_test hV (ga_certificate_scaled up um vp vm χp χm c hq hmP hmM hb h1P h1M) hT

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
