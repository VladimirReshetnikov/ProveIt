import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Mercator.CountedDiskMercatorRadialStep
import IPRADerivations.Analysis.Series.Telescoping.GaussianRationalParameterTelescope
import IPRADerivations.Analysis.Names.Scaling.GaussianNamedNaturalScale

/-! # The literal encoded radial mesh and its shared affine margins -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskMercatorRadialMesh

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (canonical qadd qmul qzero ofGaussian ofGaussian_canonical positive_product
  cleared_input_exact)
open GaussianRationalSyntheticDivision (qone qadd_congr)
open GaussianRationalMetric (bounded)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalReciprocal (bound_congr qone_bounded bounded_product_one_left)
open GaussianRationalL1 (rawGaussian rawDen raw_den_positive raw_represents)
open GaussianRationalNaturalScale (natScale natScale_as_product natScale_canonical natScale_congr
  natScale_zero natScale_add natScale_one_canonical)
open GaussianRationalParameterTelescope (step step_bound whole_step)
open GaussianCoefficientNameBounds (bounded_radius_mono)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def increment (w M : PTm n) : PTm n := step (rawGaussian w) (rawDen w) M
def node (w M i : PTm n) : PTm n := natScale i (increment w M)
def affineNode (w M i : PTm n) : PTm n := qadd qone (node w M i)
ipra_subst increment [GaussianRationalParameterTelescope.subst_step, GaussianRationalL1.subst_rawGaussian,
  GaussianRationalL1.subst_rawDen]
ipra_subst node
ipra_subst affineNode

private theorem recode_input (w : PTm n) (hw : Γ ⊢[PRAAx] canonical w) :
    Γ ⊢[PRAAx] w ≐ ofGaussian (rawGaussian w) (rawDen w) :=
  cleared_input_exact _ _ _ hw (raw_den_positive w) (raw_represents w)

theorem increment_canonical (w M : PTm n) (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] canonical (increment w M) :=
  ofGaussian_canonical _ _ (positive_product _ _ (raw_den_positive w) hM)

theorem node_zero (w M : PTm n) : Γ ⊢[PRAAx] node w M zero ≐ qzero := natScale_zero _

theorem node_end (w M : PTm n) (hw : Γ ⊢[PRAAx] canonical w) (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] node w M M ≐ w :=
  (whole_step _ _ M (raw_den_positive w) hM).eqTrans (recode_input w hw).eqSymm

theorem node_succ (w M i : PTm n) (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] node w M (succ i) ≐ qadd (node w M i) (increment w M) :=
  (natScale_congr (succ_eq_add_one i) (.eqRefl _)).eqTrans
    ((natScale_add i one (increment w M)).eqTrans
      (qadd_congr (.eqRefl _) (natScale_one_canonical _ (increment_canonical w M hM))))

theorem affine_succ (w M i : PTm n) (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] affineNode w M (succ i) ≐ qadd (affineNode w M i) (increment w M) :=
  (qadd_congr (.eqRefl _) (node_succ w M i hM)).eqTrans
    (GaussianRationalSumAlgebra.qadd_associative _ _ _).eqSymm

theorem increment_bound (w M A B : PTm n) (hM : Γ ⊢[PRAAx] le one M)
    (hB : Γ ⊢[PRAAx] le one B) (hw : Γ ⊢[PRAAx] canonical w)
    (hb : Γ ⊢[PRAAx] bounded w A B) : Γ ⊢[PRAAx] bounded (increment w M) A (B*M) :=
  step_bound _ _ _ _ _ (raw_den_positive w) hM hB
    (bound_congr (recode_input w hw) (.eqRefl _) (.eqRefl _) hb)

theorem node_bound (w M i A B : PTm n) (hM : Γ ⊢[PRAAx] le one M)
    (hB : Γ ⊢[PRAAx] le one B) (hi : Γ ⊢[PRAAx] le i M) (hw : Γ ⊢[PRAAx] canonical w)
    (hb : Γ ⊢[PRAAx] bounded w A B) : Γ ⊢[PRAAx] bounded (node w M i) A B := by
  have den := positive_product _ _ hB hM
  have prod := bounded_product_one_left den (GaussianNamedNaturalScale.natural_point_bound i)
    (increment_bound w M A B hM hB hw hb)
  exact bounded_radius_mono _ _ _ _ _ den hB
    (le_congr (show Γ ⊢[PRAAx] (A*B)*i ≐ (i*A)*B by ipra_ring)
      (show Γ ⊢[PRAAx] (A*B)*M ≐ A*(B*M) by ipra_ring) (mul_le_mul_left (A*B) hi))
    (bound_congr (natScale_as_product _ _).eqSymm (.eqRefl _) (.eqRefl _) prod)

theorem full_unit_bound (w D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hb : Γ ⊢[PRAAx] bounded w (pred D) D) : Γ ⊢[PRAAx] bounded w one one :=
  bounded_radius_mono _ _ _ _ _ hD (le_refl _)
    (le_congr (Common.mul_one_right _).eqSymm (one_mul _).eqSymm
      (le_trans (le_succ_self _) (le_congr (.eqRefl _) (Common.pos_of_one_le hD).eqSymm (le_refl _)))) hb

theorem affine_lower (w M i D : PTm n) (hM : Γ ⊢[PRAAx] le one M)
    (hD : Γ ⊢[PRAAx] le two D) (hi : Γ ⊢[PRAAx] le i M) (hw : Γ ⊢[PRAAx] canonical w)
    (hb : Γ ⊢[PRAAx] bounded w (pred D) D) : Γ ⊢[PRAAx] lower (affineNode w M i) one D := by
  have unitBall := node_bound w M i (pred D) D hM (le_trans (Common.one_le_succ _) hD) hi hw hb
  have e := GaussianReciprocalHorner.qmul_one_right (Γ := Γ) (node w M i) (natScale_canonical _ _)
  exact lower_congr (qadd_congr (.eqRefl _) e) (.eqRefl _) (.eqRefl _)
    (CountedDiskMercatorRadialStep.affine_lower (node w M i) qone D hD unitBall qone_bounded)

theorem affine_upper (w M i D : PTm n) (hM : Γ ⊢[PRAAx] le one M)
    (hD : Γ ⊢[PRAAx] le one D) (hi : Γ ⊢[PRAAx] le i M) (hw : Γ ⊢[PRAAx] canonical w)
    (hb : Γ ⊢[PRAAx] bounded w (pred D) D) : Γ ⊢[PRAAx] bounded (affineNode w M i) two one := by
  have h := full_unit_bound _ D hD (node_bound w M i (pred D) D hM hD hi hw hb)
  exact bound_congr (.eqRefl _) (show Γ ⊢[PRAAx] one+one ≐ two by ipra_ring) (.eqRefl _)
    (GaussianRationalPowerDifference.bounded_sum_one qone_bounded h)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskMercatorRadialMesh
