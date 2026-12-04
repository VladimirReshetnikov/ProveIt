import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorSharedObservation
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterWeightPrecision

/-! The literal corrected principal raw prefix can retime both raw
observation clocks with one uniform finite-row calculation. -/

set_option autoImplicit false
set_option maxHeartbeats 160000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRawPrefixRetiming

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono_one)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_den distance_triangle_same)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalRiemannRefinement (sum_distance)
open ComplexQuarticVariation (weightedPhase)
open PrincipalTaylorCommonHead (unitSample unitTable unit_table_at subst_unitTable)
open PrincipalTaylorCommonClock (add_distances)
open PrincipalTaylorCommonRowError (rawHead)
open PrincipalTaylorPoleCorrection (mean_bounded)
open PrincipalTaylorSharedObservation (rawCorrected rowCost)
open CorrectedCharacterScheduledTail (tableData subst_tableData body_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem sample_later (N K K' p p' a b tpos tneg den : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one den) (hN : Γ ⊢[PRAAx] le one N)
    (hpK : Γ ⊢[PRAAx] le p K) (hK : Γ ⊢[PRAAx] le K K') (hp : Γ ⊢[PRAAx] le p p') :
    Γ ⊢[PRAAx] distanceBounded (weightedPhase K' p' a b tpos tneg den N)
      (weightedPhase K p a b tpos tneg den N) (num 4) (unit p) := by
  have hD := unit_positive (Γ := Γ) p
  have a₁ := RawCharacterPrecision.weighted_phase_later K' p p' a b tpos tneg den N hN hp
  have a₂ := distance_radius_mono_den hD (GaussianExponentialReference.unit_monotone hpK)
    (RawCharacterWeightPrecision.weighted_phase_later K K' p a b tpos tneg den N hb hK (.andI hN hd))
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hD a₁ a₂)

theorem prefix_later (H q K K' p p' a b tpos tneg den : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one den)
    (hpK : Γ ⊢[PRAAx] le p K) (hK : Γ ⊢[PRAAx] le K K') (hp : Γ ⊢[PRAAx] le p p') :
    Γ ⊢[PRAAx] distanceBounded (rawHead H q K' p' a b tpos tneg den)
      (rawHead H q K p a b tpos tneg den) (H*num 4) (unit p) := by
  let f := CorrectedCharacterWeightedTail.body
  let x := tableData (unitTable q) q K' p' a b tpos tneg den
  let y := tableData (unitTable q) q K p a b tpos tneg den
  exact sum_distance f f H x y (num 4) (unit p) (unit_positive p) (.allI (.impI (by
    let s (v : PTm n) := Syn.shift v
    let i : PTm (n+1) := var 0
    let Δ := lt i (s H) :: Γ.map Fm.shift
    let N := succ i
    have sq : Δ ⊢[PRAAx] s q ≐ succ (pred (s q)) := by
      simpa only [Δ,s,Fm.shift,Syn.shift,Fm.subst_eq,PTm.subst_pred,ConciseIPRA.PTm.subst_succ] using hq.shift.wk
    have cap : Δ ⊢[PRAAx] bounded (unitSample (s q) N) one one :=
      bounded_radius_mono_one (Common.eqb_le_one _ _) (radius_bounded _ _ (le_refl one))
    have sample := sample_later (Γ := Δ) N (s K) (s K') (s p) (s p') (s a) (s b) (s tpos) (s tneg) (s den)
      (Order.shift_one_le hb).wk (Order.shift_one_le hd).wk (Common.one_le_succ _)
      (Order.shift_le hpK).wk (Order.shift_le hK).wk (Order.shift_le hp).wk
    have error := distance_mul_left_one (unit_positive (s p)) cap sample
    have term (t k : PTm (n+1)) : Δ ⊢[PRAAx] inst2 f i
        (tableData (unitTable (s q)) (s q) k t (s a) (s b) (s tpos) (s tneg) (s den)) ≐
        qmul (unitSample (s q) N) (weightedPhase k t (s a) (s b) (s tpos) (s tneg) (s den) N) :=
      (body_at (unitTable (s q)) (s q) k t (s a) (s b) (s tpos) (s tneg) (s den) i).eqTrans
        (qmul_congr (unit_table_at (s q) N sq) (.eqRefl _))
    simpa only [Δ,s,Syn.shift,f,x,y,i,N,subst_tableData,subst_unitTable,GaussianCoefficientNameBounds.subst_unit,
      PTm.subst_num] using distance_congr (term (s p') (s K')).eqSymm (term (s p) (s K)).eqSymm
        (one_mul _) (.eqRefl _) error)))

/-- Retiming the original principal prefix also retimes its pole
boundary at the same literal cutoff. -/
theorem corrected_later (H q K K' p p' a b tpos tneg den A z R : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hH : Γ ⊢[PRAAx] le one H)
    (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one den)
    (hz : Γ ⊢[PRAAx] bounded z R one)
    (hpK : Γ ⊢[PRAAx] le p K) (hK : Γ ⊢[PRAAx] le K K') (hp : Γ ⊢[PRAAx] le p p') :
    Γ ⊢[PRAAx] distanceBounded (rawCorrected H q K' p' a b tpos tneg den A z)
      (rawCorrected H q K p a b tpos tneg den A z) (rowCost H A R (num 4)) (unit p) := by
  let W := monus A one
  have hD := unit_positive (Γ := Γ) p
  have raw := prefix_later H q K K' p p' a b tpos tneg den (Common.pos_of_one_le hq) hb hd hpK hK hp
  have edge := sample_later H K K' p p' a b tpos tneg den hb hd hH hpK hK hp
  have one₀ := distance_mul_left_one hD (radius_bounded W one (le_refl _)) raw
  have one₁ := distance_mul_left_one hD hz raw
  have two₀ := distance_mul_left_one hD (mean_bounded q hq)
    (distance_mul_left_one hD (radius_bounded H one (le_refl _)) edge)
  exact distance_congr (.eqRefl _) (.eqRefl _) (by unfold rowCost; ipra_ring) (.eqRefl _)
    (add_distances hD (add_distances hD one₀ one₁) two₀)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRawPrefixRetiming
