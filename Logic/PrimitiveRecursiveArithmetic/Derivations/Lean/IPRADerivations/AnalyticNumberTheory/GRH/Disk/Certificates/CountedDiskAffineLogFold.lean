import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Mercator.CountedDiskMercatorFactorLog
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Certificates.CountedDiskSquaredNormLogProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Mercator.CountedDiskMercatorNormalization
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Mercator.CountedDiskMercatorSum

/-! # The original log samples of the counted affine product -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskAffineLogFold

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr length)
open GaussianRationalHorner (qadd qmul qzero)
open GaussianRationalSyntheticDivision (qone qmul_congr)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalLowerBounds (lower lower_from_representation lower_congr product_lower)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same)
open GaussianRationalFiniteProduct (qprod product_zero product_succ)
open GaussianRationalFiniteSum (sum sum_zero sum_succ)
open GaussianCoefficientNameBounds (unit unit_positive)
open CountedDiskMercatorSum (slopesBounded)
open CountedDiskMercatorNormalization (affine affineBody affine_at)
open CountedDiskMercatorRadialTelescope (logSample)
open CountedDiskMercatorFactorLog (center_sample_error)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def product (S i z : PTm n) : PTm n := qprod affineBody i (pairT S z)
def logBody : PTm 2 := logSample (fstT (var 1))
  (affine (entry (fstT (sndT (var 1))) (var 0)) (sndT (sndT (var 1))))
def logSum (S i p z : PTm n) : PTm n := sum logBody i (pairT p (pairT S z))

ipra_subst product
ipra_subst logSum

private theorem product_at_succ (S i z : PTm n) : Γ ⊢[PRAAx]
    product S (succ i) z ≐ qmul (product S i z) (affine (entry S i) z) :=
  (product_succ affineBody i (pairT S z)).eqTrans (qmul_congr (.eqRefl _) (affine_at S z i))

theorem log_at (S i p z : PTm n) : Γ ⊢[PRAAx]
    inst2 logBody i (pairT p (pairT S z)) ≐ logSample p (affine (entry S i) z) := by
  let x := pairT p (pairT S z)
  have eS : Γ ⊢[PRAAx] fstT (sndT x) ≐ S := (congrFst (snd_pair p (pairT S z))).eqTrans (fst_pair _ _)
  have ez : Γ ⊢[PRAAx] sndT (sndT x) ≐ z := (congrSnd (snd_pair p (pairT S z))).eqTrans (snd_pair _ _)
  simp only [logBody, inst2, CountedDiskMercatorRadialTelescope.subst_logSample,
    CountedDiskMercatorNormalization.subst_affine, subst_entry, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (logSample (var 0) (affine (var 1) (var 2)) : PTm 3) with
    [fst_pair p (pairT S z), entry_congr eS (Prf.eqRefl i), ez]

private theorem one_lower : Γ ⊢[PRAAx] lower (qone : PTm n) one one := by
  refine lower_from_representation qone ComplexLogarithmRemainder.oneCode one one one
    (le_refl _) (le_refl _) (GaussianRationalHorner.ofGaussian_represents _ _ (le_refl _)) ?_
  exact le_congr (.eqRefl _)
    (congrMul (.eqRefl _) (ComplexLogarithmRemainder.normSq_one.eqTrans (one_mul one).eqSymm)).eqSymm
    (le_refl _)

private def prefixLaw (S N D p z i : PTm n) : Fm PTm n := le i N ⟶
  lower (product S i z) one (pw D i) ⋏
    distanceBounded (logSample p (product S i z)) (logSum S i p z) (num 25+num 5*i) (unit p)

ipra_subst prefixLaw

private theorem prefix_zero (S N D p z : PTm n) : Γ ⊢[PRAAx] prefixLaw S N D p z zero := by
  refine .impI ?_
  let Δ := le zero N :: Γ
  have e : Δ ⊢[PRAAx] product S zero z ≐ qone := product_zero _ _
  have read : Δ ⊢[PRAAx] logSample p qone ≐ logSample p (product S zero z) := by
    ipra_congr (logSample (var 0) (var 1) : PTm 2) with [Prf.eqRefl p, e.eqSymm]
  exact .andI (lower_congr e.eqSymm (.eqRefl _) (pw_zero _).eqSymm one_lower)
    (distance_congr read (GaussianRationalFiniteSum.sum_zero logBody (pairT p (pairT S z))).eqSymm (by ipra_ring) (.eqRefl _) (center_sample_error p))

private theorem prefix_succ (S N D p z i : PTm n)
    (hD : Γ ⊢[PRAAx] le two D) (hz : Γ ⊢[PRAAx] bounded z one one)
    (hS : Γ ⊢[PRAAx] slopesBounded S N D) (ih : Γ ⊢[PRAAx] prefixLaw S N D p z i) :
    Γ ⊢[PRAAx] prefixLaw S N D p z (succ i) := by
  refine .impI ?_
  let Δ := le (succ i) N :: Γ
  let a := product S i z
  let b := affine (entry S i) z
  let A := pw D i
  let L := logSample p a
  let T := logSample p b
  have hi : Δ ⊢[PRAAx] lt i N := Prf.hyp0
  have before := ih.wk.impE (le_of_lt hi)
  have hs : Δ ⊢[PRAAx] bounded (entry S i) (pred D) D := by
    have φ := (hS.wk (ψ := le (succ i) N)).allE i
    simp only [Fm.subst_imp,subst_lt,GaussianRationalMetric.subst_bounded,
      subst_entry, Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift,LeanProofs.IPRA.PTm.subst_pred] at φ
    exact φ.impE hi
  have dpos : Δ ⊢[PRAAx] le one D := le_trans (Common.one_le_succ _) hD.wk
  have apos := pw_one_le dpos i
  have bLower : Δ ⊢[PRAAx] lower b one D :=
    CountedDiskMercatorRadialStep.affine_lower (entry S i) z D hD.wk hs hz.wk
  have e : Δ ⊢[PRAAx] product S (succ i) z ≐ qmul a b := product_at_succ S i z
  have clock : Δ ⊢[PRAAx] A*D ≐ pw D (succ i) :=
    (pw_succ D i).eqSymm
  have lowerNext := lower_congr e.eqSymm (one_mul one) clock
    (product_lower a b one A one D apos dpos before.andE₁ bLower)
  have left : Δ ⊢[PRAAx] logSample p (qmul a b) ≐ logSample p (product S (succ i) z) := by
    ipra_congr (logSample (var 0) (var 1) : PTm 2) with [Prf.eqRefl p, e.eqSymm]
  have localBound : Δ ⊢[PRAAx] distanceBounded (logSample p (product S (succ i) z)) (qadd L T)
      (num 5) (unit p) :=
    distance_congr left (.eqRefl _) (.eqRefl _) (.eqRefl _)
      (CountedDiskSquaredNormLogProduct.log_product_sample p a b A D apos dpos before.andE₁ bLower)
  have old := GaussianNameArithmetic.sum_distance L (logSum S i p z) T T
    (num 25+num 5*i) zero (unit p) (unit_positive _) before.andE₂
    (GaussianRationalPowerDifference.distance_refl_zero T (unit p) (unit_positive _))
  have read : Δ ⊢[PRAAx] qadd (logSum S i p z) T ≐ logSum S (succ i) p z :=
    ((GaussianRationalFiniteSum.sum_succ logBody i (pairT p (pairT S z))).eqTrans
      (GaussianRationalSyntheticDivision.qadd_congr (.eqRefl _) (log_at S i p z))).eqSymm
  have next := distance_triangle_same _ _ _ _ _ _ (unit_positive _) localBound old
  exact .andI lowerNext (distance_congr (.eqRefl _) read (by ipra_ring) (.eqRefl _) next)

/-- The actual affine product has a uniform coded norm margin and the
original scalar log of its squared norm agrees with the literal sum of
factor log observations, with only linear accumulation of dyadic error. -/
theorem fold_log (S N D p z : PTm n)
    (hD : Γ ⊢[PRAAx] le two D) (hz : Γ ⊢[PRAAx] bounded z one one)
    (hS : Γ ⊢[PRAAx] slopesBounded S N D) : Γ ⊢[PRAAx]
    lower (product S N z) one (pw D N) ⋏
    distanceBounded (logSample p (product S N z)) (logSum S N p z) (num 25+num 5*N) (unit p) := by
  have hD' : Γ.map Fm.shift ⊢[PRAAx] le two (Syn.shift D) := by simpa [Fm.shift, Syn.shift] using hD.shift
  have hz' : Γ.map Fm.shift ⊢[PRAAx] bounded (Syn.shift z) one one := by simpa [Fm.shift, Syn.shift] using hz.shift
  have hS' : Γ.map Fm.shift ⊢[PRAAx] slopesBounded (Syn.shift S) (Syn.shift N) (Syn.shift D) := by
    simpa [Fm.shift, Syn.shift] using hS.shift
  have all : Γ ⊢[PRAAx] .all (prefixLaw (Syn.shift S) (Syn.shift N) (Syn.shift D) (Syn.shift p) (Syn.shift z) (var 0)) := by
    ipra_qfind (⟨le_QF _ _, le_QF _ _, le_QF _ _⟩) [subst_prefixLaw]
    · exact prefix_zero S N D p z
    · exact prefix_succ _ _ _ _ _ _ hD'.wk hz'.wk hS'.wk Prf.hyp0
  have done : Γ ⊢[PRAAx] prefixLaw S N D p z N := by
    simpa only [subst_prefixLaw, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using all.allE N
  exact done.impE (le_refl _)


/-- The checked fold applied to the original selected and outside root lists. -/
theorem original_affine_product (R U p z : PTm n)
    (hR : Γ ⊢[PRAAx] CountedDiskBlaschkeCount.rootRadii R (length R))
    (hU : Γ ⊢[PRAAx] CountedDiskMercatorSchedule.outsideRoots U)
    (hz : Γ ⊢[PRAAx] bounded z one one) :
    let N := length R+length U
    let D := CountedDiskMercatorSchedule.denominator U
    let S := CountedDiskMercatorSchedule.slopes R U
    let a := CountedDiskMercatorNormalization.affineProduct R U z
    Γ ⊢[PRAAx] lower a one (pw D N) ⋏
      distanceBounded (logSample p a) (logSum S N p z) (num 25+num 5*N) (unit p) := by
  let D := CountedDiskMercatorSchedule.denominator U
  have hD : Γ ⊢[PRAAx] le two D :=
    le_trans (show Γ ⊢[PRAAx] le two (num 225) by ipra_le 223) (le_add_right _ _)
  exact fold_log _ _ D p z hD hz (CountedDiskMercatorSchedule.slopes_bounded R U hR hU)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskAffineLogFold
