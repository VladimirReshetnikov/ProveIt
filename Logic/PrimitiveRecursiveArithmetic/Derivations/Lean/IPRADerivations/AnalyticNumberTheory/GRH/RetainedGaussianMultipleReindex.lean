import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalPartialReindex
import IPRADerivations.DiophantineNumberTheory.Coprime
import IPRADerivations.Core.Reindex

/-! Exact object reindexing between positive multiples at most a finite
cutoff and their positive quotient indices. -/

set_option autoImplicit false
set_option maxHeartbeats 490000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedGaussianMultipleReindex

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq' eq_of_dvd' dvd_le')
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qzero)
open GaussianTranslatedNonconstant (recode recode_eq recode_congr)
open GaussianRationalMonicReconstruction (active active_on active_off subst_active)
open GaussianRationalPartialReindex (crossed rowSupport columnSupport partial_reindex_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The positive product indexed from zero. -/
def productIndex (d i : PTm n) : PTm n := pred (d*succ i)

/-- The positive quotient indexed from zero. Nonmultiples are sent
outside the quotient range by the cutoff term. -/
def quotientIndex (d X j : PTm n) : PTm n :=
  pred (quo (succ j) d) + sg (rem (succ j) d)*X

ipra_subst productIndex [ConciseIPRA.PTm.subst_succ]
ipra_subst quotientIndex [sg,one,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]

private theorem product_positive (d i : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] d*succ i ≐ succ (productIndex d i) :=
  Common.pos_mul (Common.pos_of_one_le hd) (Common.succ_pos i)

private theorem quotient_of_multiple (d X j : PTm n) (h : Γ ⊢[PRAAx] dvd d (succ j)) :
    Γ ⊢[PRAAx] quotientIndex d X j ≐ pred (quo (succ j) d) :=
  (congrAdd (.eqRefl _) (mul_eq_zero_of_left ((Common.congrSg h).eqTrans sg_zero))).eqTrans (add_zero _)

private theorem quotient_positive (d j : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (h : Γ ⊢[PRAAx] dvd d (succ j)) :
    Γ ⊢[PRAAx] quo (succ j) d ≐ succ (pred (quo (succ j) d)) := by
  have dp := Common.pos_of_one_le hd
  have hdj := dvd_le' dp h (Common.succ_pos j)
  exact Common.pos_of_one_le
    (Division.le_quo_of_mul_le dp (le_congr (Common.mul_one_right d).eqSymm (.eqRefl _) hdj))

theorem product_index_in_range (d X i : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (hi : Γ ⊢[PRAAx] lt i (quo X d)) :
    Γ ⊢[PRAAx] lt (productIndex d i) X :=
  le_congr (product_positive d i hd) (.eqRefl _) (Division.mul_le_of_le_quo (Common.pos_of_one_le hd) hi)

theorem multiple_quotient_in_range (d X j : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (hj : Γ ⊢[PRAAx] lt j X) (h : Γ ⊢[PRAAx] dvd d (succ j)) :
    Γ ⊢[PRAAx] lt (quotientIndex d X j) (quo X d) :=
  le_congr ((quotient_positive d j hd h).eqTrans (congrSucc (quotient_of_multiple d X j h).eqSymm))
    (.eqRefl _) (Division.quo_mono (Common.pos_of_one_le hd) hj)

theorem nonmultiple_quotient_outside (d X j : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (h : Γ ⊢[PRAAx] neg (dvd d (succ j))) :
    Γ ⊢[PRAAx] le (quo X d) (quotientIndex d X j) := by
  have sgOne : Γ ⊢[PRAAx] sg (rem (succ j) d) ≐ one := by
    refine .orE (zero_or_succ (rem (succ j) d)) ?_ ?_
    · exact .botE _ (.impE h.wk Prf.hyp0)
    · exact (Common.congrSg Prf.hyp0).eqTrans (sg_succ _)
  have part := (congrMul sgOne (.eqRefl X)).eqTrans (one_mul X)
  exact le_trans (Division.quo_le_self (Common.pos_of_one_le hd))
    (le_congr (.eqRefl _) (congrAdd (.eqRefl _) part.eqSymm) (le_add_left _ _))

theorem product_at_multiple_quotient (d X j : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (h : Γ ⊢[PRAAx] dvd d (succ j)) :
    Γ ⊢[PRAAx] productIndex d (quotientIndex d X j) ≐ j := by
  have read := (congrSucc (quotient_of_multiple d X j h)).eqTrans (quotient_positive d j hd h).eqSymm
  exact (congrPred (congrMul (.eqRefl _) read)).eqTrans
    ((congrPred (eq_of_dvd' (Common.pos_of_one_le hd) h).eqSymm).eqTrans (pred_succ j))

private theorem quotient_congr (d X : PTm n) {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] quotientIndex d X a ≐ quotientIndex d X b := by
  ipra_congr (quotientIndex (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl _,.eqRefl _,h]
    using [subst_quotientIndex]

theorem quotient_at_product (d X i : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] quotientIndex d X (productIndex d i) ≐ i := by
  have hd' := Common.pos_of_one_le hd
  have prod := (product_positive d i hd).eqSymm
  have rem := dvd_of_eq' hd' prod
  have div := Division.quo_eq_mul hd' prod
  exact (quotient_of_multiple d X _ rem).eqTrans ((congrPred div).eqTrans (pred_succ i))

/-- On the two original finite ranges, the positive product and the
quotient with out-of-range padding are inverse relations. -/
theorem crossed_indices (d X i j : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (hi : Γ ⊢[PRAAx] lt i (quo X d)) :
    Γ ⊢[PRAAx] Fm.iff (productIndex d i ≐ j) (quotientIndex d X j ≐ i) := by
  refine .andI (.impI ?_) (.impI ?_)
  · exact (quotient_congr d X Prf.hyp0).eqSymm.eqTrans (quotient_at_product d X i hd.wk)
  · let Δ := (quotientIndex d X j ≐ i) :: Γ
    have e : Δ ⊢[PRAAx] quotientIndex d X j ≐ i := Prf.hyp0
    refine .orE (eq_or_ne (rem (succ j) d) zero) ?_ ?_
    · have first : (dvd d (succ j) :: Δ) ⊢[PRAAx] productIndex d i ≐ productIndex d (quotientIndex d X j) := by
        ipra_congr (productIndex (var 0) (var 1) : PTm 2) with [.eqRefl _,e.wk.eqSymm]
          using [subst_productIndex]
      exact first.eqTrans (product_at_multiple_quotient d X j hd.wk.wk Prf.hyp0)
    · have bound := nonmultiple_quotient_outside (Γ := neg (dvd d (succ j)) :: Δ) d X j hd.wk.wk Prf.hyp0
      exact .botE _ (le_lt_absurd _ (le_congr (.eqRefl _) e.wk bound) hi.wk.wk)

def data (d X y : PTm n) : PTm n := pairT d (pairT X y)

ipra_subst data [subst_pairT]

private def productBody : PTm 2 := productIndex (fstT (var 1)) (var 0)

private def quotientBody : PTm 2 := quotientIndex (fstT (var 1)) (fstT (sndT (var 1))) (var 0)

private theorem product_body_at (d X y i : PTm n) :
    Γ ⊢[PRAAx] inst2 productBody i (data d X y) ≐ productIndex d i := by
  simp only [productBody,data,inst2,subst_productIndex,subst_fstT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (productIndex (var 0) (var 1) : PTm 2)
    with [fst_pair d (pairT X y),.eqRefl _] using [subst_productIndex]

private theorem quotient_body_at (d X y i : PTm n) :
    Γ ⊢[PRAAx] inst2 quotientBody i (data d X y) ≐ quotientIndex d X i := by
  simp only [quotientBody,data,inst2,subst_quotientIndex,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  have rest := snd_pair (Γ := Γ) d (pairT X y)
  ipra_congr (quotientIndex (var 0) (var 1) (var 2) : PTm 3)
    with [fst_pair d (pairT X y),(congrFst rest).eqTrans (fst_pair X y),.eqRefl _]
    using [subst_quotientIndex]

/-- Quotient-side row at positive index d*(i+1). -/
def multiplesBody (t : PTm 2) : PTm 2 :=
  Syn.subst ![fstT (var 1)*succ (var 0), sndT (sndT (var 1))] t

/-- Dividend-side row, with exact zero padding at the nonmultiples. -/
def maskedBody (t : PTm 2) : PTm 2 :=
  active quotientBody (Syn.subst ![succ (var 0),sndT (sndT (var 1))] t)
    (quo (fstT (sndT (var 1))) (fstT (var 1)))

theorem multiples_body_at (t : PTm 2) (d X y i : PTm n) :
    Γ ⊢[PRAAx] inst2 (multiplesBody t) i (data d X y) ≐ inst2 t (d*succ i) y := by
  simp only [multiplesBody,data,inst2,subst_reindex2,LeanProofs.IPRA.PTm.subst_mul,subst_fstT,subst_sndT,
    ConciseIPRA.PTm.subst_succ,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact congrInst2 t (congrMul (fst_pair d (pairT X y)) (.eqRefl _))
    ((congrSnd (snd_pair d (pairT X y))).eqTrans (snd_pair X y))

private theorem masked_body_at (t : PTm 2) (d X y j : PTm n) :
    Γ ⊢[PRAAx] inst2 (maskedBody t) j (data d X y) ≐
      active (quotientIndex d X j) (inst2 t (succ j) y) (quo X d) := by
  simp only [maskedBody,data,inst2,subst_active,subst_reindex2,subst_ap2,subst_fstT,subst_sndT,
    ConciseIPRA.PTm.subst_succ,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have rest := snd_pair (Γ := Γ) d (pairT X y)
  have qread := quotient_body_at (Γ := Γ) d X y j
  unfold data at qread
  ipra_congr (active (var 0) (var 1) (var 2) : PTm 3)
    with [qread,congrInst2 t (.eqRefl _) ((congrSnd rest).eqTrans (snd_pair X y)),
      congrAp2 quoF ((congrFst rest).eqTrans (fst_pair X y)) (fst_pair d (pairT X y))]
    using [subst_active,inst2]

theorem masked_at_multiple (t : PTm 2) (d X y j : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (hj : Γ ⊢[PRAAx] lt j X) (hm : Γ ⊢[PRAAx] dvd d (succ j)) :
    Γ ⊢[PRAAx] inst2 (maskedBody t) j (data d X y) ≐ inst2 t (succ j) y :=
  (masked_body_at t d X y j).eqTrans (active_on _ _ _ (multiple_quotient_in_range d X j hd hj hm))

theorem masked_at_nonmultiple (t : PTm 2) (d X y j : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (hn : Γ ⊢[PRAAx] neg (dvd d (succ j))) :
    Γ ⊢[PRAAx] inst2 (maskedBody t) j (data d X y) ≐ qzero :=
  (masked_body_at t d X y j).eqTrans (active_off _ _ _ (nonmultiple_quotient_outside d X j hd hn))

private theorem crossed_body (d X y : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] crossed productBody quotientBody (quo X d) X (data d X y) := by
  refine .allI (.impI (.allI (.impI ?_)))
  simp only [List.map_cons,Fm.shift,Syn.shift,subst_lt,subst_ap2,subst_data,Syn.subst_var,Fin.succ_zero_eq_one]
  let d' := Syn.shift (Syn.shift d)
  let X' := Syn.shift (Syn.shift X)
  let y' := Syn.shift (Syn.shift y)
  let i : PTm (n+2) := var 1
  let j : PTm (n+2) := var 0
  let Δ := lt j X' :: lt i (quo X' d') :: (Γ.map Fm.shift).map Fm.shift
  have hi : Δ ⊢[PRAAx] lt i (quo X' d') := Prf.hyp1
  have eq := crossed_indices d' X' i j (Order.shift_one_le (Order.shift_one_le hd)).wk.wk hi
  have left := product_body_at (Γ := Δ) d' X' y' i
  have right := quotient_body_at (Γ := Δ) d' X' y' j
  change Δ ⊢[PRAAx] Fm.iff (inst2 productBody i (data d' X' y') ≐ j)
    (inst2 quotientBody j (data d' X' y') ≐ i)
  exact .andI (.impI (right.wk.eqTrans (eq.wk.iffMp (left.wk.eqSymm.eqTrans Prf.hyp0))))
    (.impI (left.wk.eqTrans (eq.wk.iffMpr (right.wk.eqSymm.eqTrans Prf.hyp0))))

private theorem row_support (t : PTm 2) (d X y : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] rowSupport (multiplesBody t) productBody (quo X d) X (data d X y) := by
  refine .allI (.impI (.impI ?_))
  simp only [Syn.shift,subst_ap2,subst_data]
  let d' := Syn.shift d
  let X' := Syn.shift X
  let y' := Syn.shift y
  let i : PTm (n+1) := var 0
  let Δ := le X' (inst2 productBody i (data d' X' y')) :: lt i (quo X' d') :: Γ.map Fm.shift
  have hi : Δ ⊢[PRAAx] lt i (quo X' d') := Prf.hyp1
  have live := product_index_in_range d' X' i (Order.shift_one_le hd).wk.wk hi
  have read := product_body_at (Γ := Δ) d' X' y' i
  exact .botE _ (le_lt_absurd _ (Prf.hyp0 : Δ ⊢[PRAAx] le X' _) (lt_congr read.eqSymm (.eqRefl _) live))

private theorem column_match (t : PTm 2) (d X y j : PTm n)
    (hd : Γ ⊢[PRAAx] le one d)
    (hi : Γ ⊢[PRAAx] lt (inst2 quotientBody j (data d X y)) (quo X d)) :
    Γ ⊢[PRAAx] inst2 (multiplesBody t) (inst2 quotientBody j (data d X y)) (data d X y) ≐
      inst2 (maskedBody t) j (data d X y) := by
  have e := quotient_body_at (Γ := Γ) d X y j
  have inside := lt_congr e (.eqRefl _) hi
  have hm : Γ ⊢[PRAAx] dvd d (succ j) := by
    refine .orE (eq_or_ne (rem (succ j) d) zero) Prf.hyp0 ?_
    exact .botE _ (le_lt_absurd _ (nonmultiple_quotient_outside d X j hd.wk Prf.hyp0) inside.wk)
  have product := (product_positive d (quotientIndex d X j) hd).eqTrans
    (congrSucc (product_at_multiple_quotient d X j hd hm))
  have tRead := multiples_body_at (Γ := Γ) t d X y (inst2 quotientBody j (data d X y))
  have gRead := (masked_body_at (Γ := Γ) t d X y j).eqTrans (active_on _ _ _ inside)
  exact tRead.eqTrans ((congrInst2 t ((congrMul (.eqRefl _) (congrSucc e)).eqTrans product)
    (.eqRefl _)).eqTrans gRead.eqSymm)

private theorem column_support (t : PTm 2) (d X y : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] columnSupport (multiplesBody t) (maskedBody t) quotientBody (quo X d) X (data d X y) := by
  refine .allI (.impI (.andI (.impI ?_) (.impI ?_)))
  · simp only [Syn.shift,subst_ap2,subst_data]
    exact recode_congr (column_match t (Syn.shift d) (Syn.shift X) (Syn.shift y) (var 0)
      (Order.shift_one_le hd).wk.wk Prf.hyp0)
  · simp only [Syn.shift,subst_ap2,subst_data]
    let d' := Syn.shift d
    let X' := Syn.shift X
    let y' := Syn.shift y
    let j : PTm (n+1) := var 0
    let Δ := le (quo X' d') (inst2 quotientBody j (data d' X' y')) :: lt j X' :: Γ.map Fm.shift
    have e := quotient_body_at (Γ := Δ) d' X' y' j
    have outside := le_congr (.eqRefl _) e (Prf.hyp0 : Δ ⊢[PRAAx] le (quo X' d') _)
    have eq := (masked_body_at (Γ := Δ) t d' X' y' j).eqTrans (active_off _ _ _ outside)
    exact (recode_congr eq).eqTrans (recode_eq qzero GaussianRationalSyntheticDivision.qzero_canonical)

/-- The finite sum over dividend positions 1 through X masked by d
equals the finite sum at d, 2d, ..., floor(X/d)d. -/
theorem sum_positive_multiples (t : PTm 2) (d X y : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum (maskedBody t) X (data d X y) ≐
      GaussianRationalFiniteSum.sum (multiplesBody t) (quo X d) (data d X y) :=
  (partial_reindex_sum (multiplesBody t) (maskedBody t) productBody quotientBody
    (quo X d) X (data d X y) (crossed_body d X y hd) (row_support t d X y hd)
    (column_support t d X y hd)).eqSymm

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedGaussianMultipleReindex
