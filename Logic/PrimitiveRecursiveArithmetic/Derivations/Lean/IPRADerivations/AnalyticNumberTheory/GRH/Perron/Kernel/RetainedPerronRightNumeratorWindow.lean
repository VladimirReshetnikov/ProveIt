import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Kernel.RetainedPerronRightNumeratorCells

/-! Replace the actual finite right-edge phase window by the common numerator window. -/

set_option autoImplicit false
set_option maxHeartbeats 440000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronRightNumeratorWindow

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedFormulas (at1 at1_subst)
open LeanProofs.IPRA.Foundations.BoundedSyntax (pack projections projections_pack subst_pack)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianFactorBudget (power_positive)
open GaussianRationalDistanceOrder
  (distance_congr distance_symmetric distance_triangle_common_factor distance_triangle_scaled_left)
open GaussianRationalFiniteSum (sum multiplyBody multiply_body_at sum_multiply)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalRiemannRefinement (termsDistance sum_distance)
open GaussianRationalSyntheticDivision (qmul_congr)
open RawCharacterIntegralAnchor (inversePower subst_inversePower)
open RawCharacterCommonTaylorRow (subst_meshPrecisionAtRadius)
open RetainedKernelNumeratorPolynomial (mesh degreeCount)
open RetainedPerronNumeratorPolynomial (numeratorBuffer subst_numeratorBuffer)
open RetainedPerronRightNumeratorCells (rightNumeratorCell subst_rightNumeratorCell right_phase_cell_against_numerator_at_radius)
open RetainedRightContourValueTransfer (weightDenominator subst_weightDenominator weight_denominator_positive)
open RetainedRightPerronPhaseWindow (phaseBody phase_body_at phaseWindow cutoff_window_exact_weight
  exact_weight_phase_window_later)
open RetainedRightPerronRamp (cutoffData subst_cutoffData cutoffWindow)
open RetainedPrimePowerEulerName (clock)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def windowData (C h S H a : PTm n) : PTm n := pack ![C,h,S,H,a]
private def field (k : Fin 5) (x : PTm n) : PTm n := at1 (projections 5 k) x

private theorem subst_field {m : ℕ} (σ : Fin n → PTm m) (k : Fin 5) (x : PTm n) :
    Syn.subst σ (field k x) = field k (Syn.subst σ x) := at1_subst _ _ _

ipra_subst windowData [subst_pack]
ipra_subst mesh
ipra_subst degreeCount [PTm.subst_num]

def windowBody : PTm 2 :=
  let x := var 1
  rightNumeratorCell (field 0 x) (field 1 x) (field 2 x) (field 3 x) (field 4 x+var 0)

theorem window_body_at (C h S H a i : PTm n) :
    Γ ⊢[PRAAx] inst2 windowBody i (windowData C h S H a) ≐ rightNumeratorCell C h S H (a+i) := by
  simp only [inst2,windowBody,subst_rightNumeratorCell,subst_field,PTm.subst_add,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  let xs : Fin 5 → PTm n := ![C,h,S,H,a]
  have get (k : Fin 5) : Γ ⊢[PRAAx] field k (windowData C h S H a) ≐ xs k := projections_pack xs k
  ipra_congr (rightNumeratorCell (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [get 0,get 1,get 2,get 3,congrAdd (get 4) (.eqRefl i)] using [xs]

/-- The same selected right window and same original left-endpoint rule,
with the common numerator substituted at each physical vertex. -/
def rightNumeratorWindow (C h S H U : PTm n) : PTm n :=
  sum windowBody (two*U) (windowData C h S H (monus (S*H) U))

private theorem window_index_bound (L U i : PTm n)
    (hU : Γ ⊢[PRAAx] le U L) (hi : Γ ⊢[PRAAx] lt i (two*U)) :
    Γ ⊢[PRAAx] le (monus L U+i) (two*L) := by
  let a := monus L U
  have hLeft : Γ ⊢[PRAAx] le (a+i) (a+two*U) :=
    Common.add_le_add (le_refl a) (le_of_lt hi)
  have sumEq : Γ ⊢[PRAAx] a+two*U ≐ L+U :=
    (by ipra_ring : Γ ⊢[PRAAx] a+two*U ≐ (U+a)+U).eqTrans (congrAdd (eq_add_of_le hU).eqSymm (.eqRefl U))
  have hRight : Γ ⊢[PRAAx] le (L+U) (two*L) :=
    le_congr (.eqRefl _) (by ipra_ring) (Common.add_le_add (le_refl L) hU)
  exact le_trans (le_congr (.eqRefl _) sumEq hLeft) hRight

/-- Sum the shared numerator comparison over the entire literal window.
The two phase clocks, original right geometry, and inverse-square
coefficient denominator are retained. -/
theorem right_phase_window_against_numerator (p kB kN B N h S H U G V : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hN : Γ ⊢[PRAAx] le one N)
    (hh : Γ ⊢[PRAAx] le one h) (hS : Γ ⊢[PRAAx] le one S)
    (hU : Γ ⊢[PRAAx] le U (S*H)) (hBG : Γ ⊢[PRAAx] le B (unit G))
    (hNG : Γ ⊢[PRAAx] le N (unit G))
    (hpB : Γ ⊢[PRAAx] le p kB) (hpN : Γ ⊢[PRAAx] le p kN)
    (hV : Γ ⊢[PRAAx] le (H+two) V) :
    let C := numeratorBuffer (mesh p G V) (degreeCount p G V) B N
    Γ ⊢[PRAAx] distanceBounded (GaussianRationalHorner.qmul (inversePower two N) (phaseWindow kB kN B h S H U N))
      (rightNumeratorWindow C h S H U) ((two*U)*(num 352*pw B (num 3)))
      (weightDenominator h S*(pw N two*unit p)) := by
  intro C
  let A := monus (S*H) U
  let W := inversePower two N
  let X := cutoffData kB kN B h S H A N
  let Y := windowData C h S H A
  have hDen := positive_product _ _ (weight_denominator_positive h S hh hS)
    (positive_product _ _ (power_positive N two hN) (unit_positive p))
  apply distance_congr (sum_multiply phaseBody W (two*U) X) (.eqRefl _) (.eqRefl _) (.eqRefl _)
  refine sum_distance (multiplyBody phaseBody) windowBody (two*U) (pairT W X) Y _ _ hDen (.allI (.impI ?_))
  let sh (t : PTm n) := Syn.shift t
  let i : PTm (n+1) := var 0
  let Δ := lt i (two*sh U) :: Γ.map Fm.shift
  let a := monus (sh S*sh H) (sh U)
  let j := a+i
  let c := numeratorBuffer (mesh (sh p) (sh G) (sh V)) (degreeCount (sh p) (sh G) (sh V)) (sh B) (sh N)
  have hU' : Δ ⊢[PRAAx] le (sh U) (sh S*sh H) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,PTm.subst_mul] using hU.shift.wk
  have hBG' : Δ ⊢[PRAAx] le (sh B) (unit (sh G)) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,subst_unit] using hBG.shift.wk
  have hNG' : Δ ⊢[PRAAx] le (sh N) (unit (sh G)) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,subst_unit] using hNG.shift.wk
  have hV' : Δ ⊢[PRAAx] le (sh H+two) (sh V) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,PTm.subst_add,two,one,PTm.subst_succ,PTm.subst_zero] using hV.shift.wk
  have error := right_phase_cell_against_numerator_at_radius (sh p) (sh kB) (sh kN) (sh B) (sh N) (sh h)
    (sh S) (sh H) j (sh G) (sh V) (Order.shift_one_le hB).wk (Order.shift_one_le hN).wk
    (Order.shift_one_le hh).wk (Order.shift_one_le hS).wk
    (window_index_bound (sh S*sh H) (sh U) i hU' Prf.hyp0) hBG' hNG'
    (Order.shift_le hpB).wk (Order.shift_le hpN).wk hV'
  let x := cutoffData (sh kB) (sh kN) (sh B) (sh h) (sh S) (sh H) a (sh N)
  let v := inversePower two (sh N)
  have fromPhase := (multiply_body_at (Γ := Δ) phaseBody v i x).eqTrans
    (qmul_congr (.eqRefl v) (phase_body_at (sh kB) (sh kN) (sh B) (sh h) (sh S) (sh H) a (sh N) i))
  have fromModel := window_body_at (Γ := Δ) c (sh h) (sh S) (sh H) a i
  simpa only [termsDistance,C,W,X,Y,A,x,v,i,Δ,sh,a,j,Syn.shift,c,subst_pairT,
    subst_inversePower,subst_cutoffData,subst_windowData,subst_numeratorBuffer,subst_mesh,subst_degreeCount,
    subst_weightDenominator,subst_unit,PTm.subst_num,PTm.subst_add,PTm.subst_mul,PTm.subst_monus,
    pw,subst_ap2,two,one,PTm.subst_succ,PTm.subst_zero]
    using distance_congr fromPhase.eqSymm fromModel.eqSymm (.eqRefl _) (.eqRefl _) error

/-- Compare the original cutoff window to the common numerator. The
rounded weight and the change of Euler phase retain the original clock,
while the polynomial comparison has its own precision and disk radius. -/
theorem cutoff_window_against_numerator (s p kB kN B N h S H U G V : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hN : Γ ⊢[PRAAx] le one N)
    (hh : Γ ⊢[PRAAx] le one h) (hS : Γ ⊢[PRAAx] le one S)
    (hU : Γ ⊢[PRAAx] le U (S*H)) (hBG : Γ ⊢[PRAAx] le B (unit G))
    (hNG : Γ ⊢[PRAAx] le N (unit G))
    (hpB : Γ ⊢[PRAAx] le p kB) (hpN : Γ ⊢[PRAAx] le p kN)
    (ht : Γ ⊢[PRAAx] le (clock s) kN) (hV : Γ ⊢[PRAAx] le (H+two) V) :
    let C := numeratorBuffer (mesh p G V) (degreeCount p G V) B N
    let P := pw N two
    let D := weightDenominator h S*P
    let M := (two*U)*pw B (num 3)
    let K := unit (clock s)
    let Q := unit p
    Γ ⊢[PRAAx] distanceBounded (cutoffWindow kB s B h S H U N)
      (rightNumeratorWindow C h S H U)
      (M*((num 9*P+num 3)*Q+num 352*K)) (K*Q*D) := by
  intro C P D M K Q
  have hW := weight_denominator_positive (Γ := Γ) h S hh hS
  have hP : Γ ⊢[PRAAx] le one P := power_positive N two hN
  have hK : Γ ⊢[PRAAx] le one K := unit_positive (clock s)
  have hQ : Γ ⊢[PRAAx] le one Q := unit_positive p
  have hWK := positive_product _ _ hW hK
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ hW hP
  have rounded := cutoff_window_exact_weight kB s B h S H U N hB hh hS hN
  have retimed := distance_symmetric _ _ _ _ (positive_product _ _ hP hWK)
    (exact_weight_phase_window_later kB (clock s) kN B h S H U N hB hh hS hN ht)
  have toExact := distance_triangle_scaled_left hWK hP rounded retimed
  have toPolynomial := right_phase_window_against_numerator p kB kN B N h S H U G V
    hB hN hh hS hU hBG hNG hpB hpN hV
  have first := distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (by dsimp only [D]; ipra_ring : Γ ⊢[PRAAx] P*(weightDenominator h S*K) ≐ K*D) toExact
  have second := distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (by dsimp only [D]; ipra_ring : Γ ⊢[PRAAx] weightDenominator h S*(P*Q) ≐ Q*D) toPolynomial
  exact distance_congr (.eqRefl _) (.eqRefl _) (by dsimp only [M]; ipra_ring) (.eqRefl _)
    (distance_triangle_common_factor _ _ _ _ K _ Q D hK hQ hD first second)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronRightNumeratorWindow
