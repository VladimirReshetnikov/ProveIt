import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftPoleGrid

/-!
# Large rounded pole samples in one signed left bin

The exact strict exceedances are contained in a product of the native
abscissa and ordinate bands. The first axis includes both prescribed
selection endpoints. The second uses only the quadrature nodes.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftPoleBoxCount

open_ipra
open LeanProofs.IPRA.Foundations.BoundedReflection (sgB inst2_sgB)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank rank_mono)
open LeanProofs.IPRA.Signum (sg sg_succ)
open LeanProofs.IPRA.Common (congrSg)
open RetainedSelectedMeshSchedule (reportHeightDivisions)
open RetainedHorizontalForbiddenHeight (subst_reportHeightDivisions)
open RetainedHorizontalCostBoxCount
  (boxData subst_boxData heightBit heightBody height_body_at heightCount height_count_bound)
open RetainedLeftForbiddenAbscissa
  (bandBit bandBody bandData bandCount band_body_at band_count_scaled subst_bandData)
open RetainedLeftPoleGrid (largeBit large_bit_cases large_bit_one_iff pole_large_bits subst_largeBit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def countData (J j R N r T : PTm n) : PTm n := pairT (bandData J N r T) (boxData j R r T)

ipra_subst countData [subst_bandData, subst_boxData]

def largeMatrix (top : Bool) : PTm 3 :=
  let x := fstT (var 2)
  let y := sndT (var 2)
  let u := fstT x
  let v := fstT y
  let w := sndT x
  largeBit (fstT u) (fstT v) (sndT v) (sndT u) (var 0) (var 1) (fstT w) (sndT w) top

theorem large_matrix_at (J j R N a i r T : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] inst3 (largeMatrix top) a i (countData J j R N r T) ≐ largeBit J j R N a i r T top := by
  simp only [largeMatrix, inst3, subst_largeBit, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  have p := fst_pair (Γ := Γ) (bandData J N r T) (boxData j R r T)
  have q := snd_pair (Γ := Γ) (bandData J N r T) (boxData j R r T)
  ipra_congr (largeBit (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) top : PTm 8)
    with [p.fstE.fstE, q.fstE.fstE, q.fstE.sndE, p.fstE.sndE, .eqRefl a, .eqRefl i, p.sndE.fstE, p.sndE.sndE]
    using [countData, subst_largeBit]

private def rectangle (A B : PTm 2) : PTm 3 :=
  inst2 A (var 0) (fstT (var 2))*inst2 B (var 1) (sndT (var 2))

private theorem rectangle_at (A B : PTm 2) (a i x y : PTm n) :
    Γ ⊢[PRAAx] inst3 (rectangle A B) a i (pairT x y) ≐ inst2 A a x*inst2 B i y := by
  have e : inst3 (rectangle A B) a i (pairT x y) =
      inst2 A a (fstT (pairT x y))*inst2 B i (sndT (pairT x y)) := by
    change Syn.subst ![a, i, pairT x y]
      (inst2 A (var 0) (fstT (var 2))*inst2 B (var 1) (sndT (var 2))) = _
    simp only [PTm.subst_mul, subst_inst2, subst_fstT, subst_sndT, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [e]
  exact congrMul (congrInst2 A (.eqRefl _) (fst_pair x y)) (congrInst2 B (.eqRefl _) (snd_pair x y))

private theorem rectangle_row (A B : PTm 2) (a Q x y : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (rowB (rectangle A B))) Q (pairT a (pairT x y)) ≐
      inst2 A a x*ap2 (sumF B) Q y := by
  refine sum_scale_bounded (rowB (rectangle A B)) B Q (inst2 A a x) y (pairT a (pairT x y)) (.allI (.impI ?_))
  let s (t : PTm n) := Syn.shift t
  let Δ := lt (var 0) (s Q) :: Γ.map Fm.shift
  have e : Δ ⊢[PRAAx] inst2 (rowB (rectangle A B)) (var 0) (pairT (s a) (pairT (s x) (s y))) ≐
      inst2 A (s a) (s x)*inst2 B (var 0) (s y) := by
    rw [inst2_rowB]
    exact (congrInst3 (rectangle A B) (fst_pair _ _) (.eqRefl _) (snd_pair _ _)).eqTrans
      (rectangle_at A B (s a) (var 0) (s x) (s y))
  simpa only [Δ, s, Syn.shift, subst_pairT, subst_inst2] using e

private theorem rectangle_total (A B : PTm 2) (N Q x y : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (oB (rectangle A B))) N (pairT Q (pairT x y)) ≐
      ap2 (sumF B) Q y*ap2 (sumF A) N x := by
  refine sum_scale_bounded (oB (rectangle A B)) A N (ap2 (sumF B) Q y) x (pairT Q (pairT x y))
    (.allI (.impI ?_))
  let s (t : PTm n) := Syn.shift t
  let Δ := lt (var 0) (s N) :: Γ.map Fm.shift
  have e := (oB_at (Γ := Δ) (rectangle A B) (var 0) (s Q) (pairT (s x) (s y))).eqTrans
    ((rectangle_row A B (var 0) (s Q) (s x) (s y)).eqTrans (mul_comm _ _))
  simpa only [Δ, s, Syn.shift, subst_pairT, subst_ap2] using e

private def bandRectangle (top : Bool) : PTm 3 := rectangle (sgB bandBody) (sgB (heightBody top))

private theorem large_cell_le (J j R N a i r T : PTm n) (top : Bool)
    (posN : Γ ⊢[PRAAx] le one N) (posT : Γ ⊢[PRAAx] le one T) :
    Γ ⊢[PRAAx] le (inst3 (largeMatrix top) a i (countData J j R N r T))
      (inst3 (bandRectangle top) a i (countData J j R N r T)) := by
  let M := largeBit J j R N a i r T top
  let X := bandBit J N r T a
  let H := heightBit j R r T i top
  have rect : Γ ⊢[PRAAx] inst3 (bandRectangle top) a i (countData J j R N r T) ≐ sg X*sg H := by
    refine (rectangle_at (sgB bandBody) (sgB (heightBody top)) a i (bandData J N r T) (boxData j R r T)).eqTrans ?_
    rw [inst2_sgB, inst2_sgB]
    exact congrMul (congrSg (band_body_at J N r T a)) (congrSg (height_body_at j R r T i top))
  refine le_congr (large_matrix_at J j R N a i r T top).eqSymm rect.eqSymm ?_
  refine .orE (large_bit_cases J j R N a i r T top) ?_ ?_
  · exact le_congr Prf.hyp0.eqSymm (.eqRefl _) (zero_le _)
  · let Δ := (M ≐ one) :: Γ
    have high := (large_bit_one_iff (Γ := Γ) J j R N a i r T top).wk.iffMp Prf.hyp0
    have bits := pole_large_bits (Γ := Δ) J j R N a i r T top posN.wk posT.wk high
    have full : Δ ⊢[PRAAx] sg X*sg H ≐ one :=
      (congrMul ((congrSg bits.andE₁).eqTrans (sg_succ zero))
        ((congrSg bits.andE₂).eqTrans (sg_succ zero))).eqTrans (one_mul one)
    exact le_congr Prf.hyp0.eqSymm full.eqSymm (le_refl one)

private theorem large_row_le (J j R N a i r T : PTm n) (top : Bool)
    (posN : Γ ⊢[PRAAx] le one N) (posT : Γ ⊢[PRAAx] le one T) :
    Γ ⊢[PRAAx] le (ap2 (sumF (rowB (largeMatrix top))) i (pairT a (countData J j R N r T)))
      (ap2 (sumF (rowB (bandRectangle top))) i (pairT a (countData J j R N r T))) := by
  refine sum_le_params _ _ _ _ i (.allI (.impI ?_))
  let s (t : PTm n) := Syn.shift t
  let Δ := lt (var 0) (s i) :: Γ.map Fm.shift
  let d := countData (s J) (s j) (s R) (s N) (s r) (s T)
  rw [show Syn.shift (pairT a (countData J j R N r T)) = pairT (s a) d by
    simp only [s, d, Syn.shift, subst_pairT, subst_countData], inst2_rowB, inst2_rowB]
  have p (u : PTm n) (h : Γ ⊢[PRAAx] le one u) : Δ ⊢[PRAAx] le one (s u) := by
    simpa only [s, Δ, Fm.shift, Syn.shift, subst_le, one, PTm.subst_succ, PTm.subst_zero] using h.shift.wk
  have read (A : PTm 3) := congrInst3 (Γ := Δ) A (fst_pair (s a) d) (.eqRefl (var 0)) (snd_pair (s a) d)
  exact le_congr (read (largeMatrix top)).eqSymm (read (bandRectangle top)).eqSymm
    (large_cell_le (s J) (s j) (s R) (s N) (s a) (var 0) (s r) (s T) top (p N posN) (p T posT))

/-- The strict exceedance count of the exact rounded pole samples. -/
def largeCount (J j R N r T : PTm n) (top : Bool) : PTm n :=
  ap2 (sumF (oB (largeMatrix top))) (succ N) (pairT (reportHeightDivisions R) (countData J j R N r T))

private theorem large_count_le_product (J j R N r T : PTm n) (top : Bool)
    (posN : Γ ⊢[PRAAx] le one N) (posT : Γ ⊢[PRAAx] le one T) :
    Γ ⊢[PRAAx] le (largeCount J j R N r T top)
      (rank (heightBody top) (reportHeightDivisions R) (boxData j R r T)*bandCount J N r T) := by
  let Q := reportHeightDivisions R
  let x := countData J j R N r T
  refine le_congr (.eqRefl _)
    (rectangle_total (sgB bandBody) (sgB (heightBody top)) (succ N) Q
      (bandData J N r T) (boxData j R r T)) ?_
  refine sum_le_params _ _ _ _ (succ N) (.allI (.impI ?_))
  let s (t : PTm n) := Syn.shift t
  let Δ := lt (var 0) (s (succ N)) :: Γ.map Fm.shift
  let Q' := reportHeightDivisions (s R)
  let d := countData (s J) (s j) (s R) (s N) (s r) (s T)
  change Δ ⊢[PRAAx] le
    (inst2 (oB (largeMatrix top)) (var 0) (Syn.shift (pairT Q x)))
    (inst2 (oB (bandRectangle top)) (var 0) (Syn.shift (pairT Q x)))
  rw [show Syn.shift (pairT Q x) = pairT Q' d by
    simp only [s, Q, Q', x, d, Syn.shift, subst_pairT, subst_reportHeightDivisions, subst_countData]]
  have p (u : PTm n) (h : Γ ⊢[PRAAx] le one u) : Δ ⊢[PRAAx] le one (s u) := by
    simpa only [s, Δ, Fm.shift, Syn.shift, subst_le, one, PTm.subst_succ, PTm.subst_zero] using h.shift.wk
  exact le_congr (oB_at _ _ _ _).eqSymm (oB_at _ _ _ _).eqSymm
    (large_row_le (s J) (s j) (s R) (s N) (var 0) Q' (s r) (s T) top (p N posN) (p T posT))

/-- The exact count is bounded by the product of the native coordinate counts. -/
theorem large_count_le_box (J j R N r T : PTm n) (top : Bool)
    (posN : Γ ⊢[PRAAx] le one N) (posT : Γ ⊢[PRAAx] le one T) :
    Γ ⊢[PRAAx] le (largeCount J j R N r T top) (heightCount j R r T top*bandCount J N r T) :=
  le_trans (large_count_le_product J j R N r T top posN posT)
    (mul_le_mul_right (bandCount J N r T) (rank_mono (heightBody top) (le_succ_self _) (boxData j R r T)))

private theorem rank_cap (A : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] le (rank A N x) N := by
  refine le_congr (.eqRefl _) (Common.mul_one_right N) (sum_le_uniform_bound _ (.allI (.impI ?_)))
  rw [inst2_sgB]
  let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
  simpa only [Δ, one, Syn.shift, PTm.subst_succ, PTm.subst_zero] using
    Common.sg_le_one (Γ := Δ) (inst2 A (var 0) (Syn.shift x))

/-- The two-dimensional inverse-threshold bound on the literal grid. -/
theorem large_count_scaled (J j R N r T : PTm n) (top : Bool)
    (posN : Γ ⊢[PRAAx] le one N) (posT : Γ ⊢[PRAAx] le one T) :
    Γ ⊢[PRAAx] le (T*T*largeCount J j R N r T top)
      ((two*(num 8*N)+T)*(two*reportHeightDivisions R+T)) := by
  refine le_trans (mul_le_mul_left (T*T) (large_count_le_box J j R N r T top posN posT)) ?_
  exact le_congr (by ipra_ring) (.eqRefl _)
    (Common.mul_le_mul (band_count_scaled J N r T) (height_count_bound j R r T top))

/-- At small thresholds the entire abscissa axis gives a better bound. -/
theorem large_count_scaled_ordinate (J j R N r T : PTm n) (top : Bool)
    (posN : Γ ⊢[PRAAx] le one N) (posT : Γ ⊢[PRAAx] le one T) :
    Γ ⊢[PRAAx] le (T*largeCount J j R N r T top) (succ N*(two*reportHeightDivisions R+T)) := by
  refine le_trans (mul_le_mul_left T (large_count_le_box J j R N r T top posN posT)) ?_
  have abscissae : Γ ⊢[PRAAx] le (bandCount J N r T) (succ N) :=
    rank_cap bandBody (succ N) (bandData J N r T)
  exact le_congr (by ipra_ring) (.eqRefl _)
    (Common.mul_le_mul abscissae (height_count_bound j R r T top))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftPoleBoxCount
