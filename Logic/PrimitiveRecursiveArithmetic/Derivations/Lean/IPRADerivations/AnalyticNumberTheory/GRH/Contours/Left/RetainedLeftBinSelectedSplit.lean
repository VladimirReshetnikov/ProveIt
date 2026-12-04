import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftBinLogSlopes
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalSelectedDiskSplit

/-! The literal left-bin split on the computed selected subcircle. The
translation used by the actual selector preserves every linear factor. -/

set_option autoImplicit false
set_option maxHeartbeats 580000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftBinSelectedSplit

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (evaluate qadd qmul qzero subst_qadd)
open GaussianRationalMetric (qsub qnegative)
open GaussianRationalSyntheticDivision (qone qadd_congr qmul_congr qmul_zero_right)
open GaussianRationalSumAlgebra (qadd_associative)
open GaussianReciprocalHorner (qadd_commutative qmul_associative)
open GaussianRationalReconstruction (factors subst_factors factors_zero factors_succ subst_product)
open GaussianRationalReciprocal (power)
open RetainedHorizontalCostDiskMask (center subst_center)
open RetainedCenteredRadiusMark (radiusMarkAt translatedRoots subst_translatedRoots translated_difference)
open RetainedHorizontalSelectedDiskChart (wideQuery selectedRadius selectedVertex wide_query_point)
open RetainedHorizontalSelectedDiskNormalization (normalizedProduct)
open RetainedHorizontalSelectedDiskSplit (selected_root_product)
open RetainedHorizontalWideChart (binCenter binAtPoint atPoint diskRadius)
open RetainedHorizontalChartProduct (binSplitChart bin_split_chart_value)
open GaussianTaylorSplitCore (returnedRoots returnedLead returned_product_evaluation degree status root_count)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem factor_shift (c u r : PTm n) :
    Γ ⊢[PRAAx] qsub (qadd c u) r ≐ qadd u (qsub c r) :=
  (qadd_congr (qadd_commutative c u) (.eqRefl (qnegative r))).eqTrans (qadd_associative u c (qnegative r))

private theorem translated_factor (c R u i : PTm n) (hi : Γ ⊢[PRAAx] lt i (length R)) :
    Γ ⊢[PRAAx] qsub (qadd c u) (entry R i) ≐
      qsub (qadd (center zero true) u) (entry (translatedRoots c R) i) :=
  (factor_shift c u (entry R i)).eqTrans
    ((qadd_congr (.eqRefl _) (translated_difference c R i hi).eqSymm).eqTrans
      (factor_shift (center zero true) u (entry (translatedRoots c R) i)).eqSymm)

private theorem factors_step (c R N u i : PTm n) (hN : Γ ⊢[PRAAx] length R ≐ N) (hi : Γ ⊢[PRAAx] lt i N)
    (ih : Γ ⊢[PRAAx] factors R N (qadd c u) i ≐ factors (translatedRoots c R) N (qadd (center zero true) u) i) :
    Γ ⊢[PRAAx] factors R N (qadd c u) (succ i) ≐ factors (translatedRoots c R) N (qadd (center zero true) u) (succ i) := by
  let j := monus N (succ i)
  have hj : Γ ⊢[PRAAx] lt j (length R) := lt_congr (.eqRefl _) hN.eqSymm (Common.monus_succ_lt N i hi)
  exact (factors_succ R N (qadd c u) i).eqTrans
    ((qmul_congr (translated_factor c R u j hj) ih).eqTrans
      (factors_succ (translatedRoots c R) N (qadd (center zero true) u) i).eqSymm)

private theorem translated_product (c R N u : PTm n) (hN : Γ ⊢[PRAAx] length R ≐ N) :
    Γ ⊢[PRAAx] GaussianRationalReconstruction.product R N (qadd c u) ≐
      GaussianRationalReconstruction.product (translatedRoots c R) N (qadd (center zero true) u) := by
  let p (x : PTm n) := Syn.shift x
  let i : PTm (n+1) := var 0
  let E := factors (p R) (p N) (qadd (p c) (p u)) i ≐
    factors (translatedRoots (p c) (p R)) (p N) (qadd (center zero true) (p u)) i
  have e : Γ ⊢[PRAAx] E.subst (Syn.inst N) := by
    refine qfIndUpTo N trivial ?_ ?_
    · simpa only [E,p,i,Fm.subst_eq,subst_factors,subst_qadd,subst_center,subst_translatedRoots,
        PTm.subst_zero,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using
        ((factors_zero (Γ := Γ) R N (qadd c u)).eqTrans
          (factors_zero (translatedRoots c R) N (qadd (center zero true) u)).eqSymm)
    · simp only [E,p,i,Fm.subst_eq,subst_factors,subst_qadd,subst_center,subst_translatedRoots,
        PTm.subst_zero,Syn.subst_var,Syn.repl_zero,subst_repl_shift]
      refine .impI ?_
      let Δ := lt i (p N) :: E :: Γ.map Fm.shift
      have len : Δ ⊢[PRAAx] length (p R) ≐ p N := by
        simpa only [p,Fm.shift,Syn.shift,Fm.subst_eq,LeanProofs.IPRA.Foundations.SequenceComposition.subst_length] using hN.shift.wk.wk
      exact factors_step (p c) (p R) (p N) (p u) i len
        (Prf.hyp0 : Δ ⊢[PRAAx] lt i (p N)) (Prf.hyp1 : Δ ⊢[PRAAx] E)
  simpa only [GaussianRationalReconstruction.product,E,p,i,Fm.subst_eq,subst_factors,subst_qadd,
    subst_center,subst_translatedRoots,PTm.subst_zero,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using e

def binWideQuery (J j R ξ : PTm n) (top : Bool) : PTm n :=
  let c := binCenter J j top
  wideQuery (translatedRoots c R) (radiusMarkAt c R) ξ

def binLeading (S B T J j : PTm n) (top : Bool) : PTm n :=
  let c := binCenter J j top
  let R := returnedRoots S B T
  let X := translatedRoots c R
  qmul (returnedLead S B T) (power (selectedRadius X (radiusMarkAt c R)) (degree S B))

theorem bin_selected_value (S B T J j ξ : PTm n) (top : Bool) (hs : Γ ⊢[PRAAx] status S B ≐ one) :
    let R := returnedRoots S B T
    let X := translatedRoots (binCenter J j top) R
    Γ ⊢[PRAAx] evaluate (binSplitChart S B T J j top) (binWideQuery J j R ξ top) ≐
      qmul (binLeading S B T J j top) (normalizedProduct zero X ξ true) := by
  let c := binCenter J j top
  let N := degree S B
  let R := returnedRoots S B T
  let X := translatedRoots c R
  let a := radiusMarkAt c R
  let w := binWideQuery J j R ξ top
  let u := qmul diskRadius w
  let z : PTm n := atPoint zero w true
  let v : PTm n := selectedVertex zero X a ξ true
  let P : PTm n → PTm n → PTm n → PTm n := GaussianRationalReconstruction.product
  have len := root_count S B T hs
  have len' := (RetainedCenteredRadiusMark.translated_length c R).eqTrans len
  have read := translated_product c R N u len
  have q : Γ ⊢[PRAAx] z ≐ v := wide_query_point zero X a ξ true
  have align : Γ ⊢[PRAAx] P X N z ≐ P X N v := by
    ipra_congr (GaussianRationalReconstruction.product (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl X,.eqRefl N,q] using [P,subst_product]
  have product := read.eqTrans (align.eqTrans (selected_root_product zero X N ξ true len'))
  exact (bin_split_chart_value S B T J j w top hs).eqTrans
    ((returned_product_evaluation S B T (binAtPoint J j w top) hs).eqTrans
      ((qmul_congr (.eqRefl _) product).eqTrans (qmul_associative _ _ _).eqSymm))

theorem bin_selected_center (S B T J j : PTm n) (top : Bool) (hs : Γ ⊢[PRAAx] status S B ≐ one) :
    let X := translatedRoots (binCenter J j top) (returnedRoots S B T)
    Γ ⊢[PRAAx] evaluate (binSplitChart S B T J j top) qzero ≐
      qmul (binLeading S B T J j top) (normalizedProduct zero X qzero true) := by
  let R := returnedRoots S B T
  let c := binCenter J j top
  let X := translatedRoots c R
  let a := radiusMarkAt c R
  have e : Γ ⊢[PRAAx] binWideQuery J j R qzero top ≐ qzero :=
    (qmul_congr (.eqRefl _) (qmul_zero_right (selectedRadius X a))).eqTrans (qmul_zero_right _)
  exact (GaussianRationalReconstruction.evaluate_congr (.eqRefl _) e.eqSymm).eqTrans
    (bin_selected_value S B T J j qzero top hs)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftBinSelectedSplit
