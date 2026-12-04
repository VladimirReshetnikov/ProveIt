import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterArctangentCoherence
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterPiRadius
import IPRADerivations.Analysis.Polynomials.Coefficients.GaussianRationalCoefficientScaling
import IPRADerivations.Analysis.Geometry.Distances.GaussianEuclideanDistanceName

/-! Coherence of the actual two finite Machin sums in iPRA. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterPiObservationCoherence

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterPiObservation (arctanSample arctanBody piSample)
open CharacterPiObservationTail (arctanTail prefix_split)
open CharacterArctangentCoherence (arctan_tail_bounded)
open CharacterPiRadius (machin machin_bounded piSample_eq_machin)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (qadd_congr qadd_sub_cancel qsub_congr qmul_congr)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalSumAlgebra (qadd_associative qadd_swap_tail)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem combine_add (x y u v : PTm n) :
    Γ ⊢[PRAAx] machin (qadd x u) (qadd y v) ≐ qadd (machin x y) (machin u v) := by
  unfold machin
  exact (qadd_congr (qmul_add _ x u) (qmul_add _ y v)).eqTrans
    ((qadd_associative _ _ _).eqSymm.eqTrans
      ((qadd_congr (qadd_swap_tail _ _ _) (.eqRefl _)).eqTrans
        (qadd_associative _ _ _)))

private theorem match_cutoff (b p N : PTm n) :
    Γ ⊢[PRAAx] arctanSample b ((p+N)+num 5) ≐
      qadd (arctanSample b (p+num 5)) (arctanTail b (p+num 5) N) :=
  (GaussianRationalFiniteSum.sum_index_congr arctanBody (by ipra_ring) (.eqRefl b)).eqTrans
    (prefix_split b (p+num 5) N)

theorem pi_sample_difference (p N : PTm n) :
    Γ ⊢[PRAAx] qsub (piSample (p+N)) (piSample p) ≐
      machin (arctanTail (num 5) (p+num 5) N) (arctanTail (num 239) (p+num 5) N) := by
  let q := p+num 5
  let a := arctanSample (num 5) q
  let b := arctanSample (num 239) q
  let u := arctanTail (num 5) q N
  let v := arctanTail (num 239) q N
  have split : Γ ⊢[PRAAx] piSample (p+N) ≐ qadd (machin a b) (machin u v) := by
    have add : Γ ⊢[PRAAx] machin (arctanSample (num 5) ((p+N)+num 5))
        (arctanSample (num 239) ((p+N)+num 5)) ≐ machin (qadd a u) (qadd b v) := by
      unfold machin
      exact qadd_congr (qmul_congr (.eqRefl _) (match_cutoff (num 5) p N))
        (qmul_congr (.eqRefl _) (match_cutoff (num 239) p N))
    exact (piSample_eq_machin (p+N)).eqTrans (add.eqTrans (combine_add a b u v))
  exact (qsub_congr split (piSample_eq_machin p)).eqTrans
    (qadd_sub_cancel (machin a b) (machin u v) (GaussianRationalHorner.qadd_canonical _ _))

/-- A bound uniform in the number of additional retained Machin terms. -/
theorem pi_sample_distance (p N : PTm n) :
    Γ ⊢[PRAAx] distanceBounded (piSample (p+N)) (piSample p) (num 4)
      (pw (num 8) (p+num 5)) := by
  refine bound_congr (pi_sample_difference p N).eqSymm (.eqRefl _) (.eqRefl _) ?_
  exact machin_bounded _ _ _
    (GaussianFactorBudget.power_positive _ _ (le_of_eq_add (d := num 7) (by ipra_ring)))
    (arctan_tail_bounded (num 5) _ N (le_refl _))
    (arctan_tail_bounded (num 239) _ N (le_of_eq_add (d := num 234) (by ipra_ring)))

open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric)

theorem pi_sample_dyadic (p q : PTm n) (hpq : Γ ⊢[PRAAx] le p q) :
    Γ ⊢[PRAAx] distanceBounded (piSample q) (piSample p) one (unit p) := by
  let E := pw (num 8) (p+num 5)
  have positive : Γ ⊢[PRAAx] le one (num 8) :=
    le_of_eq_add (d := num 7) (by ipra_ring)
  have hE : Γ ⊢[PRAAx] le one E := GaussianFactorBudget.power_positive _ _ positive
  have h4 : Γ ⊢[PRAAx] le (num 4) (pw (num 8) (num 5)) :=
    le_trans (le_of_eq_add (d := num 4) (by ipra_ring))
      (le_congr (pw_one (num 8)) (.eqRefl _)
        (pw_le_pw_exp positive (le_of_eq_add (d := num 4) (by ipra_ring))))
  have h2 : Γ ⊢[PRAAx] le (unit p) (pw (num 8) p) :=
    pw_le_pw p (le_of_eq_add (d := num 6) (by ipra_ring))
  have cap : Γ ⊢[PRAAx] le (num 4*unit p) (one*E) :=
    le_congr (.eqRefl _) ((pw_add (num 8) p (num 5)).eqSymm.eqTrans (one_mul _).eqSymm)
      (le_trans (mul_le_mul_left (num 4) h2)
        (le_congr (.eqRefl _) (mul_comm _ _) (mul_le_mul_right (pw (num 8) p) h4)))
  have shifted : Γ ⊢[PRAAx] piSample (p+monus q p) ≐ piSample q := by
    ipra_congr (piSample (var 0) : PTm 1) with [(eq_add_of_le hpq).eqSymm] using
      [CharacterPiObservation.subst_piSample]
  exact distance_radius_mono _ _ _ _ _ _ hE (unit_positive p) cap
    (distance_congr shifted (.eqRefl _) (.eqRefl _) (.eqRefl _) (pi_sample_distance p (monus q p)))

theorem pi_sample_regularity (p q : PTm n) :
    Γ ⊢[PRAAx] distanceBounded (piSample p) (piSample q)
      (unit p+unit q) (unit p*unit q) := by
  have positive := GaussianRationalHorner.positive_product _ _ (unit_positive (Γ := Γ) p) (unit_positive q)
  refine .orE (le_total p q) ?_ ?_
  · exact distance_radius_mono _ _ _ _ _ _ (unit_positive p) positive.wk
      (le_of_eq_add (d := unit p*unit p) (by ipra_ring))
      (distance_symmetric _ _ one _ (unit_positive p) (pi_sample_dyadic p q Prf.hyp0))
  · exact distance_radius_mono _ _ _ _ _ _ (unit_positive q) positive.wk
      (le_of_eq_add (d := unit q*unit q) (by ipra_ring))
      (pi_sample_dyadic q p Prf.hyp0)

def machinName : PR 2 := PTm.toPR (piSample (var 0) : PTm 2)

theorem machin_name_at (p x : PTm n) : Γ ⊢[PRAAx] ap2 machinName p x ≐ piSample p := by
  simpa only [machinName, ap2, CharacterPiObservation.subst_piSample, Syn.subst_var,
    Matrix.cons_val_zero] using toPR_eq (Γ := Γ) (piSample (var 0) : PTm 2) ![p,x]

/-- The original Machin program is a regular Gaussian rational point name. -/
theorem machin_name_regular (x : PTm n) :
    Γ ⊢[PRAAx] GaussianEuclideanDistanceName.pointCN machinName x := by
  refine .allI (.allI ?_)
  exact distance_congr (machin_name_at _ _).eqSymm (machin_name_at _ _).eqSymm
    (.eqRefl _) (.eqRefl _) (pi_sample_regularity _ _)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterPiObservationCoherence
