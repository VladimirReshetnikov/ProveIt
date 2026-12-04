import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Bounds.PrincipalRegularizedBandSchedule

/-! The last incomplete residue block at an arbitrary cutoff retains
the literal samples and needs no cancellation within that block. -/

set_option autoImplicit false
set_option maxHeartbeats 100000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRawResidualBand

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (rem_lt')
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same)
open GaussianRationalHorner (positive_product)
open GaussianRationalReciprocal (bound_congr bounded_product_one_left)
open GaussianRationalSyntheticDivision (qsub_congr qadd_sub_cancel)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalFiniteSum (sum sum_canonical)

open GaussianRationalFiniteProduct (offset_at)
open GaussianUniformFiniteSumBound (summandsBounded uniform_sum_bound)
open GaussianCoefficientNameBounds (unit subst_unit unit_positive)
open GaussianPeriodicSums (row_radius_at)
open CharacterMeanZeroTable (rowBody row_body_at)
open CorrectedCharacterScheduledTail (tableData subst_tableData body_at)
open PrincipalMeanFreeTable (centeredTable centered_rows subst_centeredTable)
open PrincipalMeanFreePrefix (centeredHead regularizingFactor regularized_split)
open PrincipalTaylorPoleCorrection (mean_bounded)
open PrincipalTaylorCommonClock (add_distances)
open PrincipalTaylorSharedObservation (rawCorrected)
open PrincipalRawWeightDefect (weighted_decay chart_coordinate defectCost)
open PrincipalRegularizedBandSchedule (phaseClock window_paid window_defects)
open PrincipalZetaBoundaryBand (band_distance)
open RawCharacterRealWeightAgreement (rawClock)
open RawCharacterWeightedPhaseAgreement (coordinate displacement)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem centered_residual (q H V K p a b tpos tneg den d t : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ht : Γ ⊢[PRAAx] le (unit (d*t)) H)
    (hd : Γ ⊢[PRAAx] le one den) (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b (d*a)) :
    Γ ⊢[PRAAx] distanceBounded (centeredHead (H+V) q K p a b tpos tneg den)
      (centeredHead H q K p a b tpos tneg den) (V*num 6) (unit t) := by
  let f := CorrectedCharacterWeightedTail.body
  let x := tableData (centeredTable q) q K p a b tpos tneg den
  have eq : Γ ⊢[PRAAx] qsub (sum f (H+V) x) (sum f H x) ≐ sum (offB f) V (pairT H x) :=
    (qsub_congr (GaussianRationalMatrixFiniteSums.sum_split (Γ := Γ) f H V x) (.eqRefl (sum f H x))).eqTrans
      (qadd_sub_cancel (sum f H x) (sum (offB f) V (pairT H x)) (sum_canonical (offB f) V (pairT H x)))
  have hRows : Γ ⊢[PRAAx] summandsBounded (offB f) V (pairT H x) (num 6) (unit t) := by
    refine .allI (.impI ?_)
    let s (u : PTm n) := Syn.shift u
    let i : PTm (n+1) := var 0
    let Δ := lt i (s V) :: Γ.map Fm.shift
    let T := centeredTable (s q)
    let m := succ (s H+i)
    have hq' : Δ ⊢[PRAAx] le one (s q) := (Order.shift_one_le hq).wk
    have hmod := rem_lt' (Common.pos_of_one_le hq') m
    have hc : Δ ⊢[PRAAx] bounded (entry T (rem m (s q))) two one := by
      simpa only [T, row_body_at] using row_radius_at rowBody (s q) T two one (rem m (s q)) (centered_rows (s q) hq') hmod
    have abs : Δ ⊢[PRAAx] le (s b) (s d*s a) := by
      simpa only [Δ, s, Syn.shift, Fm.shift, subst_le, PTm.subst_mul] using hab.shift.wk
    have lo : Δ ⊢[PRAAx] le (unit (s d*s t)) (s H) := by
      simpa only [Δ, s, Syn.shift, Fm.shift, subst_le, subst_unit, PTm.subst_mul] using ht.shift.wk
    have hw := weighted_decay m (s K) (s p) (s a) (s b) (s tpos) (s tneg) (s den) (s d) (s t)
      (Common.one_le_succ _) (Order.shift_one_le hd).wk (Order.shift_one_le hb).wk abs
      (le_trans (le_trans lo (le_add_right (s H) i)) (le_succ_self _))
    have hprod := bounded_product_one_left (unit_positive (s t)) hc hw
    have read := (offset_at (Γ := Δ) f (s H) i (tableData T (s q) (s K) (s p) (s a) (s b) (s tpos) (s tneg) (s den))).eqTrans
      (body_at T (s q) (s K) (s p) (s a) (s b) (s tpos) (s tneg) (s den) (s H+i))
    simpa only [s, i, Δ, T, x, Syn.shift, subst_pairT, subst_centeredTable, subst_tableData, subst_unit, PTm.subst_num] using
      bound_congr read.eqSymm (by ipra_ring) (.eqRefl _) hprod
  exact bound_congr eq.eqSymm (.eqRefl _) (.eqRefl _)
    (uniform_sum_bound (offB f) V (pairT H x) (num 6) (unit t) (unit_positive t) hRows)

def cost (q C B : PTm n) : PTm n := C*(q*num 6)+q*defectCost B

/-- At most one incomplete residue block can be appended to the
aligned endpoint, using the same later phase and root clocks. -/
theorem residual_at_later (q H V K p a b tpos tneg den d t A z C B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hV : Γ ⊢[PRAAx] le V q) (ht : Γ ⊢[PRAAx] le (unit (d*t)) H)
    (hd : Γ ⊢[PRAAx] le one den) (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b (d*a))
    (hB : Γ ⊢[PRAAx] le (num 10*B) H)
    (hs : Γ ⊢[PRAAx] bounded (coordinate a b tpos tneg den) B one)
    (hC : Γ ⊢[PRAAx] bounded (regularizingFactor A z) C one)
    (hA : Γ ⊢[PRAAx] le one A) (hz : Γ ⊢[PRAAx] z ≐ displacement A a b tpos tneg den)
    (hp : Γ ⊢[PRAAx] le (phaseClock H V a b tpos tneg den B d t) p)
    (hK : Γ ⊢[PRAAx] le (rawClock p b) K) :
    Γ ⊢[PRAAx] distanceBounded (rawCorrected (H+V) q K p a b tpos tneg den A z)
      (rawCorrected H q K p a b tpos tneg den A z) (cost q C B) (unit t) := by
  let J := unit (d*t)
  have hJ : Γ ⊢[PRAAx] le one J := unit_positive (d*t)
  have hU := unit_positive (Γ := Γ) t
  have payment := le_trans (window_paid H V a b tpos tneg den B d t) (GaussianExponentialReference.unit_monotone hp)
  have rows := window_defects H V K p a b tpos tneg den A z B d t ht hB hs
    (chart_coordinate A a b tpos tneg den z hA hz) hd hb hab hK payment
  have hWidth := le_trans hV (le_congr (Common.mul_one_right q) (.eqRefl _) (mul_le_mul_left q hJ))
  have base := band_distance H V K p a b tpos tneg den A z (defectCost B) J t q (le_trans hJ ht) hJ hWidth rows
  have center := distance_radius_mono_same hU (mul_le_mul_right (num 6) hV)
    (centered_residual q H V K p a b tpos tneg den d t hq ht hd hb hab)
  have hq' := Common.pos_of_one_le hq
  exact distance_congr (regularized_split q (H+V) K p a b tpos tneg den A z hq').eqSymm
    (regularized_split q H K p a b tpos tneg den A z hq').eqSymm
    (by unfold cost; ipra_ring) (.eqRefl _) (add_distances hU
      (distance_mul_left_one hU hC center) (distance_mul_left_one hU (mean_bounded q hq) base))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRawResidualBand
