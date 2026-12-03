import IPRADerivations.Analysis.Polynomials.CompanionMatrices.GaussianMonicShiftedOrbit

/-!
# Specialize the original monic remainder by companion orbit sums

Every prefix of the controlled Horner reduction is the finite sum of
its incoming scalar coefficients times the corresponding cyclic stages.
This compares the two actual programs on arbitrary positive monic
degree and arbitrary input degree.
-/

namespace LeanProofs.IPRA.Analysis.GaussianMonicHornerOrbit

open_ipra
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianRationalHorner (qzero qadd qmul evaluate subst_qzero)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr qmul_zero_left)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMatrixFiniteSums
  (scalarDot scalarBody scalarData subst_scalarData scalar_body_at scalar_dot_zero)
open GaussianRationalFiniteSum (sum sum_succ)
open GaussianRationalFiberVandermonde (delta subst_delta)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianPolynomialMonicCompanion
  (values subst_values values_lookup rowShape subst_rowShape row_shape_at monicValues)
open GaussianPolynomialMonicHornerReduction
  (stage subst_stage zeroRows zero_rows_lookup stage_zero remainder)
open GaussianPolynomialMultiplicationMatrix (slot subst_slot)
open GaussianMonicCyclicBasis (orbit orbit_zero basis)
open GaussianMonicCompanionAction
  (column column_lookup scalarCompanion injectValue horner_stage_succ)
open GaussianMonicShiftedOrbit
  (weighted subst_weighted weighted_succ weighted_cell weighted_term_at orbitTable subst_orbitTable subst_column)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The actual finite companion evaluation of the first `j` input rows. -/
def prefixOrbit (F H m c j x : PTm n) : PTm n :=
  weighted F m c x j zero (values H j x)

ipra_subst prefixOrbit [subst_weighted,subst_values,ConciseIPRA.PTm.subst_zero]

private theorem orbit_shift_index (F m c x r : PTm n) {i j : PTm n} (h : Γ ⊢[PRAAx] i ≐ j) :
    Γ ⊢[PRAAx] entry (orbit F m c x i) r ≐ entry (orbit F m c x j) r := by
  ipra_congr (entry (orbit (var 0) (var 1) (var 2) (var 3) (var 4)) (var 5) : PTm 6)
    with [.eqRefl F,.eqRefl m,.eqRefl c,.eqRefl x,h,.eqRefl r]

private theorem orbit_shift_exponent (j k : PTm n) (hk : Γ ⊢[PRAAx] lt k j) : Γ ⊢[PRAAx]
    zero+slot (succ j) k ≐ one+slot j k := by
  unfold slot
  exact (zero_add _).eqTrans
    ((Common.monus_succ_of_le hk).eqTrans (by ipra_ring))

private theorem cyclic_injection (F H m c x j r : PTm n) (hr : Γ ⊢[PRAAx] lt r m) :
    Γ ⊢[PRAAx] qmul (entry (orbit F m c x zero) r) (evaluate (entry H j) x) ≐
      injectValue (evaluate (entry H j) x) m r := by
  let u := evaluate (entry H j) x
  have e : Γ ⊢[PRAAx] basis m zero r ≐ delta (succ r) m := by
    unfold basis
    ipra_congr (delta (var 0) (var 1) : PTm 2) with [by ipra_ring,.eqRefl m]
  refine (qmul_congr ((orbit_zero F m c x r hr).eqTrans e) (.eqRefl _)).eqTrans ?_
  unfold injectValue
  refine .orE (eq_or_ne (succ r) m) ?_ ?_
  · exact (qmul_congr (delta_equal _ _ Prf.hyp0) (.eqRefl _)).eqTrans
      ((GaussianRationalFiniteProduct.raw_one_left u).eqTrans
        ((GaussianTranslatedNonconstant.recode_eq _ (GaussianRationalHorner.horner_canonical _ _ _)).eqTrans
          (RationalArithmetic.select_one _ _ _ (eqb_of_eq Prf.hyp0)).eqSymm))
  · exact (qmul_congr (delta_unequal _ _ Prf.hyp0) (.eqRefl _)).eqTrans
      ((qmul_zero_left _).eqTrans (RationalArithmetic.select_zero _ _ _ (eqb_of_ne Prf.hyp0)).eqSymm)

private theorem expanded_prefix_succ (F H m c x j r : PTm n) (hr : Γ ⊢[PRAAx] lt r m) : Γ ⊢[PRAAx]
    cell (prefixOrbit F H m c (succ j) x) r zero ≐
      qadd (cell (weighted F m c x j one (values H j x)) r zero)
        (injectValue (evaluate (entry H j) x) m r) := by
  let A := orbitTable F m c x (succ j) zero
  let B := orbitTable F m c x j one
  let C := column (values H (succ j) x) (succ j)
  let D := column (values H j x) j
  let U := scalarData A C r zero
  let V := scalarData B D r zero
  have earlier : Γ ⊢[PRAAx] sum scalarBody j U ≐ sum scalarBody j V := by
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    let Δ := lt (var 0) (Syn.shift j) :: Γ.map Fm.shift
    let F' := Syn.shift F
    let H' := Syn.shift H
    let m' := Syn.shift m
    let c' := Syn.shift c
    let x' := Syn.shift x
    let j' := Syn.shift j
    let r' := Syn.shift r
    let k : PTm (n+1) := var 0
    let W' := values H' (succ j') x'
    let Z' := values H' j' x'
    have rr : Δ ⊢[PRAAx] lt r' m' := (Order.shift_lt hr).wk
    have kk : Δ ⊢[PRAAx] lt k j' := Prf.hyp0
    have kk' : Δ ⊢[PRAAx] lt k (succ j') := le_trans kk (le_succ_self _)
    have e := orbit_shift_index (Γ := Δ) F' m' c' x' r' (orbit_shift_exponent j' k kk)
    have weights := (values_lookup (Γ := Δ) H' (succ j') x' k kk').eqTrans (values_lookup H' j' x' k kk).eqSymm
    have low := weighted_term_at (Γ := Δ) F' m' c' x' (succ j') zero W' r' k rr kk'
    have high := weighted_term_at (Γ := Δ) F' m' c' x' j' one Z' r' k rr kk
    simpa only [Δ,A,B,C,D,U,V,F',H',m',c',x',j',r',k,W',Z',Syn.shift,subst_scalarData,subst_values,
      subst_orbitTable,subst_column,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using
      low.eqTrans ((qmul_congr e weights).eqTrans high.eqSymm)
  have last : Γ ⊢[PRAAx] inst2 scalarBody j U ≐ injectValue (evaluate (entry H j) x) m r := by
    have idx : Γ ⊢[PRAAx] zero+slot (succ j) j ≐ zero := by
      unfold slot
      exact (zero_add _).eqTrans ((succ_monus_succ j j).eqTrans (monus_self _))
    have e := orbit_shift_index F m c x r idx
    exact (weighted_term_at F m c x (succ j) zero (values H (succ j) x) r j hr (le_refl (succ j))).eqTrans
      ((qmul_congr e (values_lookup H (succ j) x j (le_refl (succ j)))).eqTrans
        (cyclic_injection F H m c x j r hr))
  exact (weighted_cell F m c x (succ j) zero (values H (succ j) x) r hr).eqTrans
    ((GaussianRationalFiniteSum.sum_succ scalarBody j U).eqTrans
      (qadd_congr (earlier.eqTrans (weighted_cell F m c x j one (values H j x) r hr).eqSymm) last))

private def agreement (F H m a c L x j : PTm n) : Fm PTm n := le j L ⟶
  .all (lt (var 0) (Syn.shift m) ⟶
    entry (values (stage (Syn.shift F) (Syn.shift H) (Syn.shift m) (Syn.shift a) (Syn.shift c) (Syn.shift j))
      (Syn.shift m) (Syn.shift x)) (var 0) ≐
    cell (prefixOrbit (Syn.shift F) (Syn.shift H) (Syn.shift m) (Syn.shift c) (Syn.shift j) (Syn.shift x)) (var 0) zero)

ipra_subst agreement [Syn.subst_shift,Syn.shift_subst,subst_le,subst_entry,subst_values,subst_stage,
  subst_cell,subst_prefixOrbit,ConciseIPRA.PTm.subst_zero]

private def agreementSyntax (F H m a c L x j : PTm n) : BFm n := .imp (.le j L) (.all m (.eq
  (entry (values (stage (Syn.shift F) (Syn.shift H) (Syn.shift m) (Syn.shift a) (Syn.shift c) (Syn.shift j))
      (Syn.shift m) (Syn.shift x)) (var 0))
  (cell (prefixOrbit (Syn.shift F) (Syn.shift H) (Syn.shift m) (Syn.shift c) (Syn.shift j) (Syn.shift x)) (var 0) zero)))

private theorem agreement_formula (F H m a c L x j : PTm n) :
    formula (agreementSyntax F H m a c L x j) = agreement F H m a c L x j := rfl

private theorem agreement_at (F H m a c L x j r : PTm n)
    (h : Γ ⊢[PRAAx] agreement F H m a c L x j) (hj : Γ ⊢[PRAAx] le j L)
    (hr : Γ ⊢[PRAAx] lt r m) : Γ ⊢[PRAAx] entry (values (stage F H m a c j) m x) r ≐
      cell (prefixOrbit F H m c j x) r zero := by
  have gate : Γ ⊢[PRAAx] lt r m ⟶ entry (values (stage F H m a c j) m x) r ≐
      cell (prefixOrbit F H m c j x) r zero := by
    simpa only [agreement,Fm.subst_imp,Fm.subst_eq,subst_lt,subst_cell,subst_entry,subst_stage,
      subst_values,subst_prefixOrbit,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift,
      ConciseIPRA.PTm.subst_zero] using (Prf.impE h hj).allE r
  exact .impE gate hr

private theorem agreement_zero (F H m a c x r : PTm n) (hr : Γ ⊢[PRAAx] lt r m) : Γ ⊢[PRAAx]
    entry (values (stage F H m a c zero) m x) r ≐ cell (prefixOrbit F H m c zero x) r zero := by
  have e := GaussianPolynomialMonicCompanion.values_congr (stage_zero (Γ := Γ) F H m a c)
    (.eqRefl m) (.eqRefl x)
  have low := (entry_congr e (.eqRefl r)).eqTrans
    ((values_lookup (zeroRows m a) m x r hr).eqTrans
      ((GaussianPolynomialMonicCompanion.evaluation_congr (zero_rows_lookup m a r hr) (.eqRefl _)).eqTrans
        (GaussianRationalPolynomialBuffers.zeros_evaluation _ _)))
  have high := (weighted_cell F m c x zero zero (values H zero x) r hr).eqTrans (scalar_dot_zero _ _ _ _)
  exact low.eqTrans high.eqSymm

private theorem agreement_step (F H m a c L x j r : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hF : Γ ⊢[PRAAx] rowShape F m c) (hH : Γ ⊢[PRAAx] rowShape H L a)
    (hj : Γ ⊢[PRAAx] lt j L) (hr : Γ ⊢[PRAAx] lt r m)
    (h : Γ ⊢[PRAAx] agreement F H m a c L x j) : Γ ⊢[PRAAx]
    entry (values (stage F H m a c (succ j)) m x) r ≐ cell (prefixOrbit F H m c (succ j) x) r zero := by
  let T := scalarCompanion (monicValues F m x) m
  let V := column (values (stage F H m a c j) m x) m
  let W := prefixOrbit F H m c j x
  have dot : Γ ⊢[PRAAx] scalarDot T V m r zero ≐ scalarDot T W m r zero := by
    unfold scalarDot
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    let Δ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
    let F' := Syn.shift F
    let H' := Syn.shift H
    let m' := Syn.shift m
    let a' := Syn.shift a
    let c' := Syn.shift c
    let L' := Syn.shift L
    let x' := Syn.shift x
    let j' := Syn.shift j
    let V' := column (values (stage F' H' m' a' c' j') m' x') m'
    let W' := prefixOrbit F' H' m' c' j' x'
    have hs : Δ ⊢[PRAAx] agreement F' H' m' a' c' L' x' j' := by
      simpa only [Δ,F',H',m',a',c',L',x',j',Fm.shift,Syn.shift,subst_agreement] using h.shift.wk
    have jj : Δ ⊢[PRAAx] le j' L' := le_trans (le_succ_self _) (Order.shift_lt hj).wk
    have e := (column_lookup (Γ := Δ) (values (stage F' H' m' a' c' j') m' x') m' (var 0) Prf.hyp0).eqTrans
      (agreement_at F' H' m' a' c' L' x' j' (var 0) hs jj Prf.hyp0)
    simpa only [Δ,F',H',m',a',c',x',j',V,V',W,W',Syn.shift,subst_scalarData,subst_column,
      subst_values,subst_stage,subst_prefixOrbit,ConciseIPRA.PTm.subst_zero] using
      (scalar_body_at (Γ := Δ) (Syn.shift T) V' (Syn.shift r) zero (var 0)).eqTrans
        ((qmul_congr (.eqRefl _) e).eqTrans
          (scalar_body_at (Syn.shift T) W' (Syn.shift r) zero (var 0)).eqSymm)
  exact (horner_stage_succ F H m a c j x r hm hF (row_shape_at _ _ _ _ hH hj) hr).eqTrans
    ((qadd_congr (dot.eqTrans (weighted_succ F m c x j zero (values H j x) r hm hF hr).eqSymm)
      (.eqRefl _)).eqTrans (expanded_prefix_succ F H m c x j r hr).eqSymm)

theorem actual_prefix_orbit (F H m a c L x j r : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hF : Γ ⊢[PRAAx] rowShape F m c) (hH : Γ ⊢[PRAAx] rowShape H L a)
    (hj : Γ ⊢[PRAAx] le j L) (hr : Γ ⊢[PRAAx] lt r m) : Γ ⊢[PRAAx]
    entry (values (stage F H m a c j) m x) r ≐ cell (prefixOrbit F H m c j x) r zero := by
  let A := agreementSyntax (Syn.shift F) (Syn.shift H) (Syn.shift m) (Syn.shift a) (Syn.shift c) (Syn.shift L) (Syn.shift x) (var 0)
  have all : Γ ⊢[PRAAx] .all (agreement (Syn.shift F) (Syn.shift H) (Syn.shift m) (Syn.shift a)
      (Syn.shift c) (Syn.shift L) (Syn.shift x) (var 0)) := by
    rw [← agreement_formula]
    refine LeanProofs.IPRA.Foundations.BoundedSyntaxInduction.induction A ?_ ?_
    · simp only [A,agreement_formula,subst_agreement,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
      refine .impI (.allI (.impI ?_))
      let E := lt (var 0) (Syn.shift m) :: (le zero L :: Γ).map Fm.shift
      simpa only [E,Syn.shift,subst_entry,subst_values,subst_stage,subst_cell,subst_prefixOrbit,
        ConciseIPRA.PTm.subst_zero] using
        agreement_zero (Γ := E) (Syn.shift F) (Syn.shift H) (Syn.shift m) (Syn.shift a) (Syn.shift c)
          (Syn.shift x) (var 0) Prf.hyp0
    · simp only [A,agreement_formula,subst_agreement,subst_repl_shift,Syn.subst_var,Syn.repl_zero]
      let IH := agreement (Syn.shift F) (Syn.shift H) (Syn.shift m) (Syn.shift a) (Syn.shift c) (Syn.shift L) (Syn.shift x) (var 0)
      let Δ := le (succ (var 0)) (Syn.shift L) :: IH :: Γ.map Fm.shift
      refine .impI (.allI (.impI ?_))
      let F' := Syn.shift (Syn.shift F)
      let H' := Syn.shift (Syn.shift H)
      let m' := Syn.shift (Syn.shift m)
      let a' := Syn.shift (Syn.shift a)
      let c' := Syn.shift (Syn.shift c)
      let L' := Syn.shift (Syn.shift L)
      let x' := Syn.shift (Syn.shift x)
      let E := lt (var 0) m' :: Δ.map Fm.shift
      have ih : E ⊢[PRAAx] agreement F' H' m' a' c' L' x' (var 1) := by
        have h : Δ ⊢[PRAAx] IH := Prf.hyp1
        simpa only [E,IH,F',H',m',a',c',L',x',Fm.shift,subst_agreement,Syn.shift,Syn.subst_var,
          Fin.succ_zero_eq_one] using h.shift.wk
      have kk : E ⊢[PRAAx] lt (var 1) L' := by
        have k : Δ ⊢[PRAAx] lt (var 0) (Syn.shift L) := Prf.hyp0
        simpa only [E, L', Syn.shift, subst_lt, Syn.subst_var, Fin.succ_zero_eq_one] using (Order.shift_lt k).wk
      have mm : E ⊢[PRAAx] le one m' := by
        have mh : Δ ⊢[PRAAx] le one (Syn.shift m) := by simpa [Δ,Fm.shift,Syn.shift] using hm.shift.wk.wk
        simpa [E,m',Fm.shift,Syn.shift] using mh.shift.wk
      have ff : E ⊢[PRAAx] rowShape F' m' c' := by
        have fh : Δ ⊢[PRAAx] rowShape (Syn.shift F) (Syn.shift m) (Syn.shift c) := by
          simpa only [Δ,Fm.shift,Syn.shift,subst_rowShape] using hF.shift.wk.wk
        simpa only [E,F',m',c',Fm.shift,Syn.shift,subst_rowShape] using fh.shift.wk
      have gg : E ⊢[PRAAx] rowShape H' L' a' := by
        have gh : Δ ⊢[PRAAx] rowShape (Syn.shift H) (Syn.shift L) (Syn.shift a) := by
          simpa only [Δ,Fm.shift,Syn.shift,subst_rowShape] using hH.shift.wk.wk
        simpa only [E,H',L',a',Fm.shift,Syn.shift,subst_rowShape] using gh.shift.wk
      simpa only [E,Δ,IH,F',H',m',a',c',L',x',Syn.shift,subst_cell,subst_entry,subst_values,subst_stage,
        subst_prefixOrbit,ConciseIPRA.PTm.subst_zero,ConciseIPRA.PTm.subst_succ,Syn.subst_var,Fin.succ_zero_eq_one] using
        agreement_step (Γ := E) _ _ _ _ _ _ _ (var 1) (var 0) mm ff gg kk Prf.hyp0 ih
  have h : Γ ⊢[PRAAx] agreement F H m a c L x j := by
    simpa only [subst_agreement,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero] using all.allE j
  exact agreement_at F H m a c L x j r h hj hr

/-- The controlled monic remainder at the original scalar parameter
equals the complete finite evaluation of the input polynomial on the
original cyclic basis. -/
theorem actual_remainder_orbit_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 8
    (le one (var 2) ⟶ rowShape (var 0) (var 2) (var 4) ⟶ rowShape (var 1) (succ (var 6)) (var 3) ⟶
      lt (var 7) (var 2) ⟶
      entry (values (remainder (var 0) (var 1) (var 2) (var 3) (var 4) (var 6)) (var 2) (var 5)) (var 7) ≐
        cell (prefixOrbit (var 0) (var 1) (var 2) (var 4) (succ (var 6)) (var 5)) (var 7) zero) :=
  closeUniv 8 (.impI (.impI (.impI (.impI
    (actual_prefix_orbit _ _ _ _ _ _ _ _ _ Prf.hyp1.wk.wk hyp2 Prf.hyp1 (le_refl _) Prf.hyp0)))))

end LeanProofs.IPRA.Analysis.GaussianMonicHornerOrbit
