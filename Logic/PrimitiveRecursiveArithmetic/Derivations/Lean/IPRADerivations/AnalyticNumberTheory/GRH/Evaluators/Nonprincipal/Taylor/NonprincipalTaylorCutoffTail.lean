import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Taylor.NonprincipalTaylorUnitWeight
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.CorrectedCharacterAbel
import IPRADerivations.Analysis.Series.ReciprocalSquares.GaussianScaledReciprocalSquareInterval

/-!
# Inverse-square cutoff bound for the literal Taylor fold

The exact tail of a fixed table at a fixed harmonic mesh inherits the
finite reciprocal-square telescope from its literal scalar weights.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalTaylorCutoffTail

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (rem_lt')
open CharacterMeanZeroTable (rowBody row_body_at)
open GaussianPeriodicSums (rowRadius subst_rowRadius row_radius_at)
open NonprincipalTaylorCoefficientProgram (body data body_at coefficient subst_data)
open NonprincipalTaylorWeightBounds (weight summand_factor subst_weight)
open GaussianRationalMetric (bounded subst_bounded distanceBounded)
open GaussianRationalHorner (positive_product)
open GaussianRationalReciprocal (bounded_product bound_congr)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianFactorBudget (power_positive)
open GeneratedExponentTables (block count)
open NonprincipalExponentCoefficient (valueTable)
open QuarticTaylorCoefficientProgram (anchor)
open GaussianRationalSyntheticDivision (qsub_congr qadd_sub_cancel)
open GaussianRationalFiniteSum (sum sum_canonical)
open GaussianScaledReciprocalSquareInterval (rows tail_bound)

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The scalar Taylor weight has inverse-square decay at every positive
integer summation index of the literal coefficient. -/
def inverseSquareWeights (p a j : PTm k) : Fm PTm k := .all
  (le one (var 0) ⟶ bounded (weight (Syn.shift p) (Syn.shift a) (Syn.shift j) (var 0))
    one (var 0*var 0))

ipra_subst inverseSquareWeights [Syn.subst_shift,Syn.shift_subst,one,
  ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]

private theorem weight_at (p a j m : PTm k) (hw : Γ ⊢[PRAAx] inverseSquareWeights p a j)
    (hm : Γ ⊢[PRAAx] le one m) : Γ ⊢[PRAAx] bounded (weight p a j m) one (m*m) := by
  apply Prf.impE ?_ hm
  simpa only [inverseSquareWeights,Fm.subst_imp,subst_le,subst_bounded,subst_weight,
    Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift,PTm.subst_mul,one,
    ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using hw.allE m

/-- Change only the cutoff of a fixed literal Taylor fold. A pointwise
inverse-square weight bound pays for the entire window uniformly in length. -/
theorem cutoff_distance (C q N L p a j R : PTm k)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hN : Γ ⊢[PRAAx] le one N)
    (hrows : Γ ⊢[PRAAx] rowRadius rowBody q C R one)
    (hweights : Γ ⊢[PRAAx] inverseSquareWeights p a j) :
    Γ ⊢[PRAAx] distanceBounded (coefficient C (N+L) p q a j) (coefficient C N p q a j) R N := by
  let x := data C p q a j
  let y := pairT N x
  have htail : Γ ⊢[PRAAx] rows (offB body) N R one y := by
    refine .allI ?_
    let Δ := Γ.map Fm.shift
    let s (x : PTm k) := Syn.shift x
    let i : PTm (k+1) := var 0
    let m := succ (s N+i)
    let r := rem m (s q)
    have hqs : Δ ⊢[PRAAx] s q ≐ succ (pred (s q)) := by
      simpa only [s,Δ,Fm.shift,Fm.subst_eq,ConciseIPRA.PTm.subst_succ,PTm.subst_pred,Syn.shift]
        using hq.shift
    have hrs : Δ ⊢[PRAAx] rowRadius rowBody (s q) (s C) (s R) one := by
      simpa only [s,Δ,Fm.shift,Syn.shift,subst_rowRadius,one,ConciseIPRA.PTm.subst_succ,
        ConciseIPRA.PTm.subst_zero] using hrows.shift
    have hws : Δ ⊢[PRAAx] inverseSquareWeights (s p) (s a) (s j) := by
      simpa only [s,Δ,Fm.shift,Syn.shift,subst_inverseSquareWeights] using hweights.shift
    have hrow : Δ ⊢[PRAAx] bounded (entry (s C) r) (s R) one := by
      simpa only [row_body_at] using row_radius_at rowBody _ _ _ _ r hrs (rem_lt' hqs m)
    have hm : Δ ⊢[PRAAx] le one m := Common.one_le_succ _
    have fold := (GaussianRationalFiniteProduct.offset_at (Γ := Δ) body (s N) i (data (s C) (s p) (s q) (s a) (s j))).eqTrans
      ((body_at (s N+i) (s C) (s p) (s q) (s a) (s j)).eqTrans
        (summand_factor (s C) (s p) (s q) (s a) (s j) m))
    simpa only [Δ,s,x,y,i,m,Syn.shift,subst_data,subst_pairT,one,
      ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using
      bound_congr fold.eqSymm (Common.mul_one_right _) (.eqRefl _)
        (bounded_product _ _ _ _ _ _ (le_refl one) (positive_product _ _ hm hm) hrow
          (weight_at (s p) (s a) (s j) m hws hm))
  have hsum := tail_bound (offB body) N L R one y hN (le_refl one) htail
  have eq := (qsub_congr (GaussianRationalMatrixFiniteSums.sum_split (Γ := Γ) body N L x) (.eqRefl _)).eqTrans
    (qadd_sub_cancel _ _ (sum_canonical (offB body) L y))
  exact bound_congr eq.eqSymm (.eqRefl _) (one_mul _) hsum

theorem inverse_square_weights (p a j : PTm k) (ha : Γ ⊢[PRAAx] le (num 3) a) :
    Γ ⊢[PRAAx] inverseSquareWeights p a j := by
  refine .allI (.impI ?_)
  let Δ := le one (var 0) :: Γ.map Fm.shift
  let i : PTm (k+1) := var 0
  let s (x : PTm k) := Syn.shift x
  have hi : Δ ⊢[PRAAx] le one i := Prf.hyp0
  have has : Δ ⊢[PRAAx] le (num 3) (s a) := by
    simpa only [Δ,s,Syn.shift,Fm.shift,subst_le,PTm.subst_num] using ha.shift.wk
  have hin := NonprincipalTaylorUnitWeight.weight_bounded_by_power (s p) (s a) (s j) i hi
  have hc : Δ ⊢[PRAAx] pw i (num 3) ≐ i*(i*i) :=
    (congrAp2 powF (by ipra_ring) (.eqRefl i)).eqTrans
      ((pw_add i one two).eqTrans (congrMul (Common.pw_one i) (Common.pw_two i)))
  have hcap : Δ ⊢[PRAAx] le (i*(i*i)) (one*pw i (s a)) :=
    le_congr hc (one_mul _).eqSymm (pw_le_pw_exp hi has)
  exact bounded_radius_mono _ _ _ _ _ (power_positive _ _ hi) (positive_product _ _ hi hi) hcap hin

private theorem anchor_lower (J : PTm k) : Γ ⊢[PRAAx] le (num 3) (anchor J) := by
  have base : Γ ⊢[PRAAx] le (num 3) (pw two two) :=
    le_congr (.eqRefl _) (Common.pw_two two).eqSymm (le_of_eq_add (d := one) (by ipra_ring))
  have ten : Γ ⊢[PRAAx] le (pw two two) (pw two (num 10)) :=
    pw_le_pw_exp Common.one_le_two (le_of_eq_add (d := num 8) (by ipra_ring))
  have hJ : Γ ⊢[PRAAx] le one (J+num 12) :=
    le_trans (Common.one_le_succ (num 11)) (le_add_left (num 12) J)
  have mul : Γ ⊢[PRAAx] le (pw two (num 10)) (anchor J) :=
    le_congr (Common.mul_one_right _ ) (.eqRefl _)
      (mul_le_mul_left (pw two (num 10)) (power_positive _ two hJ))
  exact le_trans (le_trans base ten) mul

/-- At the report anchor the cutoff difference of the actual retained
Taylor fold is at most the explicit character radius divided by its
positive initial cutoff, uniformly in the degree and the window length. -/
theorem retained_cutoff_distance (q b N L t p J j : PTm k)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hb : Γ ⊢[PRAAx] lt b (count q))
    (hN : Γ ⊢[PRAAx] le one N) :
    let T := entry (block q) b
    let C := valueTable (sndT T) q (fstT T) t
    Γ ⊢[PRAAx] distanceBounded (coefficient C (N+L) p q (anchor J) j)
      (coefficient C N p q (anchor J) j) (pw (num 3) (num 8)) N :=
  cutoff_distance _ _ _ _ _ _ _ _ hq hN
    (CorrectedCharacterAbel.retained_original_radius q b t (Common.one_le_of_pos hq) hb)
    (inverse_square_weights p (anchor J) j (anchor_lower J))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalTaylorCutoffTail
