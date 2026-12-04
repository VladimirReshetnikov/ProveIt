import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Schedule.RetainedRightPerronSeparation
import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Averages.RetainedPrimeAverageUnsmoothing
import IPRADerivations.Analysis.Integration.Quadrature.GaussianRationalQuadratureDifference
import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Contraction.BlockFamily

/-! The exact two-cutoff decomposition of the scalar sampled Perron
window and its correspondence with the original ramp. -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightPerronRamp

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedFormulas (at1 at1_subst)
open LeanProofs.IPRA.Foundations.BoundedSyntax (pack projections projections_pack subst_pack)
open GaussianRationalHorner (qmul canonical_unique represents_congr ofGaussian_canonical)
open GaussianRationalReciprocal (reciprocal)
open GaussianRationalMetric (qsub qsub_represents qsub_canonical distanceBounded)
open GaussianRationalRoundedPower (multiplication_difference)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open GaussianRationalNaturalScale (natScale)
open GaussianRationalFiniteSum (sum termsEqual)
open GaussianRationalQuadratureDifference (differenceBody difference_body_at finite_sum_difference)
open GaussianRationalSumSegments (segment subst_segment)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_represents)
open RetainedRightContourRootSum (rowWeight kernel weightRows subst_weightRows contourStep kernelDenominator)
open RetainedRightPerronSeparation (scalarCell scalarBody scalarPerronWindow scalar_perron_row_at)
open RetainedPrimeAverageUnsmoothing (rampNumerator)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem right_mul_difference (a b c : PTm n) :
    Γ ⊢[PRAAx] qsub (qmul a c) (qmul b c) ≐ qmul (qsub a b) c :=
  (qsub_congr (qmul_commutative a c) (qmul_commutative b c)).eqTrans
    ((multiplication_difference c a b).eqTrans (qmul_commutative c (qsub a b)))

/-- The single-cutoff scalar Perron row with the original kernel phase
clock, original factor `h*z*(z+1)`, and the Euler phase of N. -/
def cutoffCell (p s B h S H j N : PTm n) : PTm n :=
  let phase := natScale (pw B (num 3)) (ComplexPhase.sample p B (S*H) j S)
  let w := qmul (contourStep S) (qmul phase (reciprocal (kernelDenominator h S H j)))
  scalarCell s S H j w N

ipra_subst cutoffCell [ComplexPhase.subst_sample]

/-- The smoothing difference uses exactly the two original phases. -/
theorem scalar_cell_cutoffs (p s y h S H j N : PTm n) :
    Γ ⊢[PRAAx] scalarCell s S H j (rowWeight p y h S H j) N ≐
      qsub (cutoffCell p s (y+h) h S H j N) (cutoffCell p s y h S H j N) := by
  let A := natScale (pw (y+h) (num 3)) (ComplexPhase.sample p (y+h) (S*H) j S)
  let B := natScale (pw y (num 3)) (ComplexPhase.sample p y (S*H) j S)
  let R := reciprocal (kernelDenominator h S H j)
  let D := contourStep S
  let V := ComplexQuarticVariation.weightedPhase (RetainedPrimePowerEulerName.clock s)
    (RetainedPrimePowerEulerName.clock s) two one j (S*H) S N
  have changeWeight := (multiplication_difference (Γ := Γ) D (qmul A R) (qmul B R)).eqTrans
    (qmul_congr (.eqRefl _) (right_mul_difference A B R))
  exact ((right_mul_difference (qmul D (qmul A R)) (qmul D (qmul B R)) V).eqTrans
    (qmul_congr changeWeight (.eqRefl V))).eqSymm

def cutoffData (p s B h S H a N : PTm n) : PTm n := pack ![p,s,B,h,S,H,a,N]
private def field (k : Fin 8) (x : PTm n) : PTm n := at1 (projections 8 k) x
private theorem subst_field {m : ℕ} (σ : Fin n → PTm m) (k : Fin 8) (x : PTm n) :
    Syn.subst σ (field k x) = field k (Syn.subst σ x) := at1_subst _ _ _

ipra_subst cutoffData [subst_pack]

def cutoffBody : PTm 2 :=
  let d := var 1
  cutoffCell (field 0 d) (field 1 d) (field 2 d) (field 3 d) (field 4 d) (field 5 d)
    (field 6 d+var 0) (field 7 d)

theorem cutoff_body_at (p s B h S H a N i : PTm n) :
    Γ ⊢[PRAAx] inst2 cutoffBody i (cutoffData p s B h S H a N) ≐ cutoffCell p s B h S H (a+i) N := by
  simp only [inst2,cutoffBody,subst_cutoffCell,subst_field,PTm.subst_add,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  let xs : Fin 8 → PTm n := ![p,s,B,h,S,H,a,N]
  have get (k : Fin 8) : Γ ⊢[PRAAx] field k (cutoffData p s B h S H a N) ≐ xs k := projections_pack xs k
  ipra_congr (cutoffCell (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
    with [get 0,get 1,get 2,get 3,get 4,get 5,congrAdd (get 6) (.eqRefl i),get 7] using [xs]

/-- Sum the single-cutoff rows on the same prescribed selected window. -/
def cutoffWindow (p s B h S H U N : PTm n) : PTm n :=
  sum cutoffBody (two*U) (cutoffData p s B h S H (monus (S*H) U) N)

/-- Exact separation of the original smoothing into two scalar windows. -/
theorem scalar_window_cutoffs (p s y h S H U N : PTm n) (hU : Γ ⊢[PRAAx] le U (S*H)) :
    Γ ⊢[PRAAx] scalarPerronWindow p s y h S H U N ≐
      qsub (cutoffWindow p s (y+h) h S H U N) (cutoffWindow p s y h S H U N) := by
  let a := monus (S*H) U
  let M := two*U
  let W := segment (weightRows p y h S H) a M
  let T := pairT N (RetainedRightPerronSeparation.data s zero zero S H a W)
  let X := cutoffData p s (y+h) h S H a N
  let Y := cutoffData p s y h S H a N
  refine (GaussianRationalFiniteSum.sum_congr_bounded scalarBody (differenceBody cutoffBody cutoffBody) M T
    (pairT X Y) (.allI (.impI ?_))).eqTrans (finite_sum_difference cutoffBody cutoffBody M X Y)
  let sh (x : PTm n) := Syn.shift x
  let i : PTm (n+1) := var 0
  let Δ := lt i (two*sh U) :: Γ.map Fm.shift
  let a' := monus (sh S*sh H) (sh U)
  let j := a'+i
  let X' := cutoffData (sh p) (sh s) (sh y+sh h) (sh h) (sh S) (sh H) a' (sh N)
  let Y' := cutoffData (sh p) (sh s) (sh y) (sh h) (sh S) (sh H) a' (sh N)
  have hUs : Δ ⊢[PRAAx] le (sh U) (sh S*sh H) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,PTm.subst_mul] using hU.shift.wk
  have e := (scalar_perron_row_at (sh p) (sh s) (sh y) (sh h) (sh S) (sh H) (sh U) (sh N) i hUs Prf.hyp0).eqTrans
    (scalar_cell_cutoffs (sh p) (sh s) (sh y) (sh h) (sh S) (sh H) j (sh N))
  have f := (difference_body_at (Γ := Δ) cutoffBody cutoffBody i X' Y').eqTrans
    (qsub_congr (cutoff_body_at _ _ _ _ _ _ _ _ _) (cutoff_body_at _ _ _ _ _ _ _ _ _))
  simpa only [termsEqual,T,X,Y,W,a,M,Δ,i,j,sh,Syn.shift,a',X',Y',subst_pairT,subst_segment,
    subst_weightRows,RetainedRightPerronSeparation.subst_data,subst_cutoffData,PTm.subst_add,
    PTm.subst_mul,PTm.subst_monus,two,one,PTm.subst_succ,PTm.subst_zero] using e.eqTrans f.eqSymm

private theorem radius_difference (a b h : PTm n)
    (hb : Γ ⊢[PRAAx] le b a) (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] qsub (radiusPoint a h) (radiusPoint b h) ≐ radiusPoint (monus a b) h := by
  let A := radiusNumerator a
  let B := radiusNumerator b
  let C := radiusNumerator (monus a b)
  have eq : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (GaussianRootAlgebra.sub A B) C := by
    apply GaussianRootAlgebra.equal_of_values
    · have e := natEq (eq_add_of_le hb)
      dsimp only [A,B,C,radiusNumerator]
      rw [GaussianRootAlgebra.re_sub]
      simp only [ComplexLogarithmRemainder.eval_re_code,ZT.toZ_ofNat,Q.mk_add,map_add] at *
      linear_combination e
    · dsimp only [A,B,C,radiusNumerator]
      rw [GaussianRootAlgebra.im_sub]
      simp only [ComplexLogarithmRemainder.eval_im_code,ZT.toZ_ofNat,Q.mk_zero,map_zero,sub_zero]
  exact canonical_unique _ _ C h (qsub_canonical _ _) (ofGaussian_canonical _ _ hh) hh
    (represents_congr (.eqRefl _) eq (.eqRefl _) (qsub_represents _ _ A B h hh
      (radius_represents a h hh) (radius_represents b h hh))) (radius_represents _ _ hh)

/-- The two scalar positive-part values combine to the report's exact
ramp, with a common oriented normalization. -/
theorem cutoff_values_ramp (Z y h N : PTm n) (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] qsub (qmul Z (radiusPoint (monus (y+h) N) h)) (qmul Z (radiusPoint (monus y N) h)) ≐
      qmul Z (radiusPoint (rampNumerator y h N) h) :=
  (multiplication_difference Z _ _).eqTrans (qmul_congr (.eqRefl _)
    (radius_difference _ _ _ (LeanProofs.IPRA.AnalyticNumberTheory.BlockFamily.monus_le_monus (le_add_right y h)) hh))

/-- Two quantitative single-cutoff Perron bounds imply the corresponding
bound for the literal scalar multiplier around the original ramp. -/
theorem scalar_ramp_error (p s y h S H U N Z A B D : PTm n)
    (hU : Γ ⊢[PRAAx] le U (S*H)) (hh : Γ ⊢[PRAAx] le one h) (hD : Γ ⊢[PRAAx] le one D)
    (hu : Γ ⊢[PRAAx] distanceBounded (cutoffWindow p s (y+h) h S H U N)
      (qmul Z (radiusPoint (monus (y+h) N) h)) A D)
    (hl : Γ ⊢[PRAAx] distanceBounded (cutoffWindow p s y h S H U N)
      (qmul Z (radiusPoint (monus y N) h)) B D) :
    Γ ⊢[PRAAx] distanceBounded (scalarPerronWindow p s y h S H U N)
      (qmul Z (radiusPoint (rampNumerator y h N) h)) (A+B) D :=
  distance_congr (scalar_window_cutoffs p s y h S H U N hU).eqSymm (cutoff_values_ramp Z y h N hh)
    (.eqRefl _) (.eqRefl _) (GaussianNamedDifference.difference_distance _ _ _ _ _ _ _ hD hu hl)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightPerronRamp
