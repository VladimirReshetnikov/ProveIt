import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Bounds.PrincipalZetaBoundaryCell
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalMeanFreeShell
import IPRADerivations.Analysis.Series.Telescoping.GaussianRationalParameterTelescope
import IPRADerivations.Analysis.FiniteOperations.FiniteSums.GaussianUniformFiniteSumBound

/-! Finite propagation of the first-order defects of the actual
unrestricted pole-corrected principal prefix. -/

set_option autoImplicit false
set_option maxHeartbeats 70000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalZetaBoundaryBand

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedSyntax (pack projections projections_pack subst_pack)
open LeanProofs.IPRA.Foundations.BoundedFormulas (at1 at1_subst)
open GaussianRationalHorner (qadd qmul positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalSyntheticDivision (qone qsub_congr)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalParameterTelescope (forward forward_at forward_sum)
open GaussianUniformFiniteSumBound (summandsBounded uniform_sum_bound)
open GaussianCoefficientNameBounds (unit unit_positive)
open ComplexQuarticVariation (weightedPhase subst_weightedPhase)
open PrincipalMeanFreePrefix (baseRegularized regularizingFactor subst_plainHead)
open PrincipalZetaBoundaryCell (firstOrderRatio adjacent_bound)
open PrincipalTaylorSharedObservation (rawCorrected)
open PrincipalMeanFreeShell (regularized_cutoff)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst regularizingFactor [GaussianDominantPairAlgebra.subst_radiusPoint]
ipra_subst baseRegularized [GaussianDominantPairAlgebra.subst_radiusPoint]
ipra_subst firstOrderRatio [GaussianDominantPairAlgebra.subst_radiusPoint]

private def pathData (H K p a b tpos tneg den A z : PTm n) : PTm n :=
  pack ![H,K,p,a,b,tpos,tneg,den,A,z]

ipra_subst pathData [subst_pack]

private def pathTerm : PTm 11 :=
  baseRegularized (var 1+var 0) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7)
    (var 8) (var 9) (var 10)

private def pathBody : PTm 2 :=
  Syn.subst (Fin.cases (var 0) (fun j => at1 (projections 10 j) (var 1))) pathTerm

private theorem path_at (H K p a b tpos tneg den A z i : PTm n) :
    Γ ⊢[PRAAx] inst2 pathBody i (pathData H K p a b tpos tneg den A z) ≐
      baseRegularized (H+i) K p a b tpos tneg den A z := by
  let xs : Fin 10 → PTm n := ![H,K,p,a,b,tpos,tneg,den,A,z]
  have read : Γ ⊢[PRAAx] inst2 pathBody i (pack xs) ≐ Syn.subst (Fin.cases i xs) pathTerm := by
    rw [pathBody,inst2,Syn.subst_subst]
    apply Prf.eqCongr
    intro j
    cases j using Fin.cases with
    | zero => simp only [Fin.cases_zero, Syn.subst_var, Matrix.cons_val_zero]; exact .eqRefl _
    | succ j => simpa only [Fin.cases_succ, at1_subst, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one] using
        projections_pack (Γ := Γ) xs j
  have args : Fin.cases i xs = ![i,H,K,p,a,b,tpos,tneg,den,A,z] := by
    funext j
    fin_cases j <;> rfl
  rw [args] at read
  simp only [pathTerm, subst_baseRegularized, PTm.subst_add, Syn.subst_var] at read
  exact read

private theorem cutoff_congr (K p a b tpos tneg den A z : PTm n) {M N : PTm n}
    (h : Γ ⊢[PRAAx] M ≐ N) :
    Γ ⊢[PRAAx] baseRegularized M K p a b tpos tneg den A z ≐ baseRegularized N K p a b tpos tneg den A z := by
  ipra_congr (baseRegularized (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7)
    (var 8) (var 9) : PTm 10) with [h, .eqRefl _, .eqRefl _, .eqRefl _, .eqRefl _,
      .eqRefl _, .eqRefl _, .eqRefl _, .eqRefl _, .eqRefl _]

def defect (H K p a b tpos tneg den A z E D : PTm n) : Fm PTm n :=
  let W := weightedPhase K p a b tpos tneg den
  distanceBounded (qmul (firstOrderRatio H (qadd (regularizingFactor A z) qone))
    (W (succ H))) (W H) E (H*D)

ipra_subst defect [GaussianRationalHorner.subst_qmul, GaussianRationalSyntheticDivision.subst_qone]

def defects (H V K p a b tpos tneg den A z E D : PTm n) : Fm PTm n :=
  let s (u : PTm n) := Syn.shift u
  .all (lt (var 0) (s V) ⟶ defect (s H+var 0) (s K) (s p) (s a) (s b) (s tpos) (s tneg)
    (s den) (s A) (s z) (s E) (s D))

ipra_subst defects [Syn.subst_shift, Syn.shift_subst]

private theorem defect_at (H V K p a b tpos tneg den A z E D i : PTm n)
    (h : Γ ⊢[PRAAx] defects H V K p a b tpos tneg den A z E D)
    (hi : Γ ⊢[PRAAx] lt i V) :
    Γ ⊢[PRAAx] defect (H+i) K p a b tpos tneg den A z E D := by
  have row : Γ ⊢[PRAAx] lt i V ⟶ defect (H+i) K p a b tpos tneg den A z E D := by
    simpa only [defects, Fm.subst_imp, subst_lt, subst_defect, PTm.subst_add, Syn.subst_var,
      Syn.inst_zero, Syn.subst_inst_shift] using h.allE i
  exact .impE row hi

private theorem uniform_adjacent (H K p a b tpos tneg den A z E D : PTm n)
    (hH : Γ ⊢[PRAAx] le one H) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] defect H K p a b tpos tneg den A z E D) :
    Γ ⊢[PRAAx] distanceBounded (baseRegularized (succ H) K p a b tpos tneg den A z)
      (baseRegularized H K p a b tpos tneg den A z) E D := by
  have hHD := positive_product _ _ hH hD
  exact distance_radius_mono _ _ _ _ _ _ hHD hD (le_of_eq_add (d := zero) (by ipra_ring))
    (adjacent_bound H K p a b tpos tneg den A z E (H*D) hH hHD h)

/-- A bounded interval of relative defects controls the cutoff change
of the same unrestricted pole-corrected prefix. -/
theorem prefix_distance (H V K p a b tpos tneg den A z E D : PTm n)
    (hH : Γ ⊢[PRAAx] le one H) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] defects H V K p a b tpos tneg den A z E D) :
    Γ ⊢[PRAAx] distanceBounded (baseRegularized (H+V) K p a b tpos tneg den A z)
      (baseRegularized H K p a b tpos tneg den A z) (V*E) D := by
  let x := pathData H K p a b tpos tneg den A z
  have rows : Γ ⊢[PRAAx] summandsBounded (forward pathBody) V x E D := by
    refine .allI (.impI ?_)
    let s (u : PTm n) := Syn.shift u
    let i : PTm (n+1) := var 0
    let Δ := lt i (s V) :: Γ.map Fm.shift
    have hi : Δ ⊢[PRAAx] le one (s H+i) := le_trans (Order.shift_one_le hH).wk (le_add_right _ _)
    have hs : Γ.map Fm.shift ⊢[PRAAx] defects (s H) (s V) (s K) (s p) (s a) (s b) (s tpos) (s tneg)
        (s den) (s A) (s z) (s E) (s D) := by
      simpa only [s, Fm.shift, Syn.shift, subst_defects] using h.shift
    have hh := defect_at (Γ := Δ) _ _ _ _ _ _ _ _ _ _ _ _ _ i hs.wk Prf.hyp0
    have bd := uniform_adjacent _ _ _ _ _ _ _ _ _ _ _ _ hi (Order.shift_one_le hD).wk hh
    have e0 := path_at (Γ := Δ) (s H) (s K) (s p) (s a) (s b) (s tpos) (s tneg) (s den) (s A) (s z) i
    have e1 := path_at (Γ := Δ) (s H) (s K) (s p) (s a) (s b) (s tpos) (s tneg) (s den) (s A) (s z) (succ i)
    have e := cutoff_congr (Γ := Δ) (s K) (s p) (s a) (s b) (s tpos) (s tneg) (s den) (s A) (s z) (add_succ (s H) i)
    simpa only [x, s, i, Δ, Syn.shift, subst_pathData, forward_at] using
      bound_congr (qsub_congr (e1.eqTrans e).eqSymm e0.eqSymm) (.eqRefl _) (.eqRefl _) bd
  have e0 := path_at (Γ := Γ) H K p a b tpos tneg den A z zero
  have eV := path_at (Γ := Γ) H K p a b tpos tneg den A z V
  have e := cutoff_congr (Γ := Γ) K p a b tpos tneg den A z (add_zero H)
  exact bound_congr ((forward_sum pathBody V x).eqTrans (qsub_congr eV (e0.eqTrans e)))
    (.eqRefl _) (.eqRefl _) (uniform_sum_bound _ _ _ _ _ hD rows)

/-- A band of width at most S times its geometric scale accumulates
at most S times the scaled first-order defect. -/
theorem band_distance (H V K p a b tpos tneg den A z E U t S : PTm n)
    (hH : Γ ⊢[PRAAx] le one H) (hU : Γ ⊢[PRAAx] le one U)
    (hV : Γ ⊢[PRAAx] le V (S*U))
    (h : Γ ⊢[PRAAx] defects H V K p a b tpos tneg den A z E (U*unit t)) :
    Γ ⊢[PRAAx] distanceBounded (baseRegularized (H+V) K p a b tpos tneg den A z)
      (baseRegularized H K p a b tpos tneg den A z) (S*E) (unit t) := by
  have ht := unit_positive (Γ := Γ) t
  have hD := positive_product _ _ hU ht
  refine distance_radius_mono _ _ _ _ _ _ hD ht ?_ (prefix_distance H V K p a b tpos tneg den A z E _ hH hD h)
  exact le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right (E*unit t) hV)

/-- A common-clock band comparison of the literal pole-corrected
principal cutoffs using only the adjacent first-order weight defects. -/
theorem regularized_band (q H L K p a b tpos tneg den R d t S A z C E : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b (d*a))
    (hd : Γ ⊢[PRAAx] le one den) (hR : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one)
    (hRs : Γ ⊢[PRAAx] le R H) (ht : Γ ⊢[PRAAx] le (unit (d*t)) H)
    (hL : Γ ⊢[PRAAx] le (q*L) (S*unit (d*t))) (hP : Γ ⊢[PRAAx] le (d*t) p)
    (hC : Γ ⊢[PRAAx] bounded (regularizingFactor A z) C one)
    (h : Γ ⊢[PRAAx] defects H (q*L) K p a b tpos tneg den A z E (unit (d*t)*unit t)) :
    Γ ⊢[PRAAx] distanceBounded (rawCorrected (H+q*L) q K p a b tpos tneg den A z)
      (rawCorrected H q K p a b tpos tneg den A z)
      (C*(two*(q*two)*(num 3+S*(num 9*R+two)))+S*E) (unit t) :=
  regularized_cutoff q H L K p a b tpos tneg den R d t S A z C (S*E) hq hb hab hd hR hRs ht hL hP hC
    (band_distance H (q*L) K p a b tpos tneg den A z E (unit (d*t)) t S
      (le_trans (unit_positive (d*t)) ht) (unit_positive (d*t)) hL h)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalZetaBoundaryBand
