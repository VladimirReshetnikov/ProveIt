import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterArctanQuadratureClock
import IPRADerivations.Analysis.Geometry.Distances.GaussianEuclideanDistanceName
import IPRADerivations.Analysis.Names.Rates.GaussianNamedDiagonalRate

/-!
# Cauchy regularity of the literal Machin branches

The same scaled arctangent truncations used by the full-turn sampler form
regular Gaussian rational point names. This includes the two literal bases
five and 239.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterArctanBranchRegularity

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterArctanQuadratureClock (branchF branch_at branch_error cutoff meshSize meshStage)
open CharacterArctanFiniteComparison (gridSum)
open CharacterMachinPhaseAlgebra (twiceImaginary)
open CharacterPiObservation (arctanSample subst_arctanSample)
open CharacterArctangentCoherence (arctan_sample_distance)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalMetric (bounded bounded_of_same_denominator distanceBounded)
open GaussianRationalHorner (ofGaussian ofGaussian_represents positive_product)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_radius_mono_den
  distance_symmetric distance_triangle_same)
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameEquivalence (crossEquivalent point_at_later)
open GaussianNamedDiagonalRate (cross_of_diagonal_rate)
open ComplexLogarithmRemainder (code normSq normSq_eval eval_re_code eval_im_code)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem twice_bound : Γ ⊢[PRAAx] bounded (twiceImaginary : PTm n) two one := by
  let a : PTm n := code (ZT.ofNat zero) (ZT.ofNat two)
  have hn : Γ ⊢[PRAAx] normSq a ≐ two*two := by
    apply deriveNat
    simp only [a, normSq_eval, eval_re_code, eval_im_code, ZT.toZ_ofNat]
    ipra_simps
    ring
  exact bounded_of_same_denominator (le_refl one) (ofGaussian_represents _ _ (le_refl one))
    (le_congr hn.eqSymm (.eqRefl _) (le_refl _))

private theorem tail_denominator_positive (b p : PTm n) (hb : Γ ⊢[PRAAx] le (num 5) b) :
    Γ ⊢[PRAAx] le one (num 7*(b*pw (num 8) (cutoff p))) := by
  have hb' : Γ ⊢[PRAAx] le one b := le_trans (le_of_eq_add (d := num 4) (by ipra_ring)) hb
  have h8 : Γ ⊢[PRAAx] le one (num 8) := le_of_eq_add (d := num 7) (by ipra_ring)
  have h7 : Γ ⊢[PRAAx] le one (num 7) := le_of_eq_add (d := num 6) (by ipra_ring)
  exact positive_product _ _ h7
    (positive_product _ _ hb' (GaussianFactorBudget.power_positive _ _ h8))

private theorem tail_clock (b p : PTm n) (hb : Γ ⊢[PRAAx] le (num 5) b) :
    Γ ⊢[PRAAx] le ((two*num 8)*unit p) (one*(num 7*(b*pw (num 8) (cutoff p)))) := by
  have hExp : Γ ⊢[PRAAx] le (num 4+p) (cutoff p) :=
    le_of_eq_add (d := num 4) (by unfold cutoff; ipra_ring)
  have hBase : Γ ⊢[PRAAx] le two (num 8) := le_of_eq_add (d := num 6) (by ipra_ring)
  have hTwo : Γ ⊢[PRAAx] le one (two : PTm n) := le_succ_self one
  have hNat : Γ ⊢[PRAAx] pw two (num 4) ≐ two*num 8 :=
    (pw_numeral 2 4).eqTrans (by ipra_ring)
  have he : Γ ⊢[PRAAx] pw two (num 4+p) ≐ (two*num 8)*unit p :=
    (pw_add two (num 4) p).eqTrans (congrMul hNat (.eqRefl _))
  have hpow := le_trans (pw_le_pw_exp hTwo hExp) (pw_le_pw (cutoff p) hBase)
  have hb' : Γ ⊢[PRAAx] le one b := le_trans (le_of_eq_add (d := num 4) (by ipra_ring)) hb
  have h7 : Γ ⊢[PRAAx] le one (num 7) := le_of_eq_add (d := num 6) (by ipra_ring)
  have hmul := mul_le_mul_right (pw (num 8) (cutoff p)) (positive_product _ _ h7 hb')
  exact le_trans (le_congr he (.eqRefl _) hpow) (le_congr (by ipra_ring) (by ipra_ring) hmul)

private theorem regular_ordered (b p q : PTm n) (hb : Γ ⊢[PRAAx] le (num 5) b)
    (hpq : Γ ⊢[PRAAx] le p q) :
    Γ ⊢[PRAAx] distanceBounded (ap2 branchF q b) (ap2 branchF p b) one (unit p) := by
  let a := cutoff p
  let c := cutoff q
  let d := monus c a
  have hac : Γ ⊢[PRAAx] le a c := add_le_add_right (num 5) (add_le_add_right (num 3) hpq)
  have hf : Γ ⊢[PRAAx] arctanSample b (a+d) ≐ arctanSample b c := by
    ipra_congr (arctanSample (var 0) (var 1) : PTm 2)
      with [.eqRefl b, (eq_add_of_le hac).eqSymm] using [subst_arctanSample]
  have hq := GaussianRationalSyntheticDivision.qmul_congr (.eqRefl (twiceImaginary : PTm n)) hf
  have hD := tail_denominator_positive b p hb
  have h := GaussianRationalRoundedPower.distance_mul_left_one hD twice_bound (arctan_sample_distance b a d hb)
  exact distance_congr (hq.eqTrans (branch_at q b).eqSymm) (branch_at p b).eqSymm
    (.eqRefl _) (.eqRefl _)
    (distance_radius_mono _ _ _ _ _ _ hD (unit_positive p) (tail_clock b p hb) h)

theorem branch_distance (b p q : PTm n) (hb : Γ ⊢[PRAAx] le (num 5) b) :
    Γ ⊢[PRAAx] distanceBounded (ap2 branchF p b) (ap2 branchF q b)
      (unit p+unit q) (unit p*unit q) := by
  have hden := positive_product _ _ (unit_positive (Γ := Γ) p) (unit_positive q)
  refine .orE (le_total p q) ?_ ?_
  · exact distance_radius_mono _ _ _ _ _ _ (unit_positive p) hden.wk
      (le_of_eq_add (d := unit p*unit p) (by ipra_ring))
      (distance_symmetric _ _ one _ (unit_positive p) (regular_ordered b p q hb.wk Prf.hyp0))
  · exact distance_radius_mono _ _ _ _ _ _ (unit_positive q) hden.wk
      (le_of_eq_add (d := unit q*unit q) (by ipra_ring))
      (regular_ordered b q p hb.wk Prf.hyp0)

/-- Every literal branch at a base of at least five is a regular point name. -/
theorem branch_regular (b : PTm n) (hb : Γ ⊢[PRAAx] le (num 5) b) :
    Γ ⊢[PRAAx] GaussianEuclideanDistanceName.pointCN branchF b := by
  refine .allI (.allI ?_)
  have hs : (Γ.map Fm.shift).map Fm.shift ⊢[PRAAx] le (num 5) (Syn.shift (Syn.shift b)) := by
    simpa only [Fm.shift, Syn.shift, subst_le, PTm.subst_num] using hb.shift.shift
  exact branch_distance _ (var 1) (var 0) hs

/-- Exact native readback on the cofinal reciprocal grids chosen by the Machin branch. -/
def gridReadback (f : PR 2) (x b : PTm n) : Fm PTm n :=
  .all (ap2 f (meshStage (var 0)) (Syn.shift x) ≐ gridSum (Syn.shift b) (meshSize (var 0)))

private theorem native_diagonal (f : PR 2) (x b p : PTm n) (hf : Γ ⊢[PRAAx] pointCN f x)
    (hb : Γ ⊢[PRAAx] le (num 5) b)
    (hr : Γ ⊢[PRAAx] ap2 f (meshStage p) x ≐ gridSum b (meshSize p)) :
    Γ ⊢[PRAAx] distanceBounded (ap2 f p x) (ap2 branchF p b) (num 3) (unit p) := by
  have hp : Γ ⊢[PRAAx] le p (meshStage p) :=
    le_of_eq_add (d := p+num 13) (by unfold meshStage; ipra_ring)
  have hU := unit_positive (Γ := Γ) p
  have hnative := distance_symmetric _ _ two (unit p) hU (point_at_later f x p (meshStage p) hf hp)
  have hB : Γ ⊢[PRAAx] le (unit p) (pw two (p+num 6)) :=
    pw_le_pw_exp (le_succ_self one) (le_add_right p (num 6))
  have hbranch := distance_congr hr.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (distance_radius_mono_den hU hB (branch_error b p hb))
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ two one (unit p) hU hnative hbranch)

/-- A regular native name with the exact reciprocal grid readback is
cross-equivalent to the literal Machin branch. -/
theorem cross_from_grid_readback (f : PR 2) (x b : PTm n)
    (hf : Γ ⊢[PRAAx] pointCN f x) (hb : Γ ⊢[PRAAx] le (num 5) b)
    (hr : Γ ⊢[PRAAx] gridReadback f x b) :
    Γ ⊢[PRAAx] crossEquivalent f branchF x b := by
  apply cross_of_diagonal_rate f branchF x b (num 3) hf (branch_regular b hb)
  refine .allI ?_
  have hF : Γ.map Fm.shift ⊢[PRAAx] pointCN f (Syn.shift x) :=
    GaussianEuclideanDistanceName.shift_pointCN hf
  have hB : Γ.map Fm.shift ⊢[PRAAx] le (num 5) (Syn.shift b) := by
    simpa only [Fm.shift, Syn.shift, subst_le, PTm.subst_num] using hb.shift
  have hR : Γ.map Fm.shift ⊢[PRAAx]
      ap2 f (meshStage (var 0)) (Syn.shift x) ≐ gridSum (Syn.shift b) (meshSize (var 0)) := hr.allOpen
  simpa only [Syn.shift, PTm.subst_num] using
    native_diagonal f (Syn.shift x) (Syn.shift b) (var 0) hF hB hR

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterArctanBranchRegularity
