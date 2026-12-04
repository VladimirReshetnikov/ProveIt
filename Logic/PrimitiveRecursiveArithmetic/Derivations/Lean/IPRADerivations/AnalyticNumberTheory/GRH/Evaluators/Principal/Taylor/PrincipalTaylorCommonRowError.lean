import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorCommonHead
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorPoleCorrection

/-! Transfer the checked scalar-row error to the actual principal
Dirichlet prefix and its finite pole correction at the same query. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorCommonRowError

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianCoefficientNameBounds (bounded_radius_mono_one)
open GaussianDominantPairAlgebra (radius_bounded)
open GaussianRationalFiniteSum (sum)
open GaussianRationalFubini (rowSumBody)
open GaussianRationalRiemannRefinement (termsDistance sum_distance)
open RetainedTaylorFiniteExponential (cell)
open RetainedExponentialFoldComparison (finiteWeight weightRows weight_row_at subst_weightRows)
open CorrectedCharacterScheduledTail (tableData subst_tableData body_at)
open ComplexQuarticVariation (weightedPhase subst_weightedPhase)
open PrincipalTaylorCommonHead (unitSample unitTable sharedData finiteHead unit_table_at principal_row subst_unitTable subst_sharedData)
open PrincipalTaylorPoleCorrection (boundaryValue mean_bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rawHead (H q K p a b tpos tneg den : PTm n) : PTm n :=
  sum CorrectedCharacterWeightedTail.body H (tableData (unitTable q) q K p a b tpos tneg den)

ipra_subst rawHead [subst_tableData,subst_unitTable]

private theorem unit_sample_bounded (q i : PTm n) : Γ ⊢[PRAAx] bounded (unitSample q i) one one :=
  bounded_radius_mono_one (Common.eqb_le_one _ _) (radius_bounded _ _ (le_refl one))

/-- A single uniform row comparison controls the whole original
principal prefix with a unit factor for its exact coprime bits. -/
theorem raw_head_against_finite (H q K p a b tpos tneg den A j d z E D : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hD : Γ ⊢[PRAAx] le one D)
    (hw : Γ ⊢[PRAAx] weightRows H K p a b tpos tneg den A j d z E D) :
    Γ ⊢[PRAAx] distanceBounded (rawHead H q K p a b tpos tneg den) (finiteHead q H j A z d) (H*E) D := by
  let x := tableData (unitTable q) q K p a b tpos tneg den
  let y := pairT (succ d) (sharedData q j A z)
  exact sum_distance CorrectedCharacterWeightedTail.body (rowSumBody cell) H x y _ _ hD
    (.allI (.impI (by
      let sh (t : PTm n) := Syn.shift t
      let i : PTm (n+1) := var 0
      let Δ := lt i (sh H) :: Γ.map Fm.shift
      have qs : Δ ⊢[PRAAx] sh q ≐ succ (pred (sh q)) := by
        simpa only [Δ,sh,Fm.shift,Syn.shift,PTm.subst_pred,ConciseIPRA.PTm.subst_succ,Fm.subst_eq] using hq.shift.wk
      have ws : Δ ⊢[PRAAx] weightRows (sh H) (sh K) (sh p) (sh a) (sh b) (sh tpos) (sh tneg)
          (sh den) (sh A) (sh j) (sh d) (sh z) (sh E) (sh D) := by
        simpa only [Δ,sh,Fm.shift,Syn.shift,subst_weightRows] using hw.shift.wk
      have row := weight_row_at (sh H) (sh K) (sh p) (sh a) (sh b) (sh tpos) (sh tneg)
        (sh den) (sh A) (sh j) (sh d) (sh z) (sh E) (sh D) i ws (Prf.hyp0 : Δ ⊢[PRAAx] lt i (sh H))
      have err := distance_mul_left_one (Order.shift_one_le hD).wk (unit_sample_bounded (sh q) (succ i)) row
      have lhs := (body_at (Γ := Δ) (unitTable (sh q)) (sh q) (sh K) (sh p) (sh a) (sh b)
        (sh tpos) (sh tneg) (sh den) i).eqTrans (qmul_congr (unit_table_at (sh q) (succ i) qs) (.eqRefl _))
      have rhs := principal_row (sh q) (sh j) (sh A) (sh z) i (sh d) qs
      simpa only [sh,i,Δ,x,y,Syn.shift,subst_tableData,subst_unitTable,subst_sharedData,subst_pairT,
        ConciseIPRA.PTm.subst_succ] using
        distance_congr lhs.eqSymm rhs.eqSymm (one_mul _) (.eqRefl _) err)))

/-- The same scalar comparison at the cutoff controls the pole
correction, with one factor H for its boundary power. -/
theorem boundary_against_finite (H q K p a b tpos tneg den A j d z E D : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hD : Γ ⊢[PRAAx] le one D)
    (hH : Γ ⊢[PRAAx] le one H)
    (hw : Γ ⊢[PRAAx] weightRows H K p a b tpos tneg den A j d z E D) :
    Γ ⊢[PRAAx] distanceBounded (boundaryValue q H (weightedPhase K p a b tpos tneg den H))
      (boundaryValue q H (finiteWeight A j d z H)) (H*E) D := by
  have hEq : Γ ⊢[PRAAx] H ≐ succ (pred H) := Common.pos_of_one_le hH
  have hi : Γ ⊢[PRAAx] lt (pred H) H :=
    lt_congr (.eqRefl _) hEq.eqSymm (Order.lt_succ_of_le (le_refl _))
  have row := weight_row_at H K p a b tpos tneg den A j d z E D (pred H) hw hi
  have raw : Γ ⊢[PRAAx] weightedPhase K p a b tpos tneg den (succ (pred H)) ≐
      weightedPhase K p a b tpos tneg den H := by
    ipra_congr (weightedPhase (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
      with [.eqRefl K,.eqRefl p,.eqRefl a,.eqRefl b,.eqRefl tpos,.eqRefl tneg,.eqRefl den,hEq.eqSymm]
  have finite : Γ ⊢[PRAAx] finiteWeight A j d z (succ (pred H)) ≐ finiteWeight A j d z H := by
    ipra_congr (finiteWeight (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl A,.eqRefl j,.eqRefl d,.eqRefl z,hEq.eqSymm]
  have err := distance_mul_left_one hD (mean_bounded q hq) (distance_mul_left_one hD
    (radius_bounded H one (le_refl one)) (distance_congr raw finite (.eqRefl _) (.eqRefl _) row))
  exact distance_congr (.eqRefl _) (.eqRefl _) (one_mul _) (.eqRefl _) err

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorCommonRowError
