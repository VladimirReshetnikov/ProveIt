import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Mercator.CountedDiskMercatorLogCell
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Mercator.CountedDiskMercatorRadialMesh

/-! # Telescope the original finite Mercator and scalar logarithm increments -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskMercatorRadialTelescope

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (canonical qadd qzero positive_product)
open GaussianRationalSyntheticDivision (qone qsub_congr qadd_congr)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalLowerBounds (lower_congr)
open GaussianRationalNaturalScale (natScale_canonical)
open GaussianRationalParameterTelescope (forward forward_at forward_sum)
open GaussianRationalRiemannRefinement (termsDistance sum_distance)
open GaussianFiniteLogarithmPolynomial (value sourceTerm)
open GaussianPositiveRationalLogarithm (sample)
open GaussianPositiveRationalLogarithmSignedIncrement (observed)
open GaussianCoefficientNameBounds (unit unit_positive)
open CountedDiskMercatorLogStep (normNum normDen)
open CountedDiskMercatorLogCell (realTwice real_twice_sub comparisonError comparisonDen compare_increment)
open CountedDiskMercatorRadialMesh (increment node affineNode node_succ affine_succ node_zero node_end
  increment_canonical increment_bound node_bound affine_lower affine_upper full_unit_bound)
open CountedDiskMercatorCell (degree)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def logSample (p q : PTm n) : PTm n := sample p (normNum q) (normDen q)
ipra_subst logSample [normNum, normDen]

private def logBody : PTm 2 :=
  logSample (fstT (var 1)) (affineNode (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0))
private def realBody : PTm 2 :=
  realTwice (value (fstT (var 1)) (node (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)))
private def data (r w M : PTm n) : PTm n := pairT r (pairT w M)
ipra_subst data

private theorem log_read (p w M i : PTm n) : Γ ⊢[PRAAx]
    inst2 logBody i (data p w M) ≐ logSample p (affineNode w M i) := by
  let x := data p w M
  have hp : Γ ⊢[PRAAx] fstT x ≐ p := fst_pair _ _
  have hw : Γ ⊢[PRAAx] fstT (sndT x) ≐ w :=
    (congrFst (snd_pair p (pairT w M))).eqTrans (fst_pair _ _)
  have hM : Γ ⊢[PRAAx] sndT (sndT x) ≐ M :=
    (congrSnd (snd_pair p (pairT w M))).eqTrans (snd_pair _ _)
  have h : Γ ⊢[PRAAx] logSample (fstT x) (affineNode (fstT (sndT x)) (sndT (sndT x)) i) ≐
      logSample p (affineNode w M i) := by
    ipra_congr (logSample (var 0) (affineNode (var 1) (var 2) (var 3)) : PTm 4) with
      [hp, hw, hM, Prf.eqRefl i]
  simpa only [logBody, inst2, subst_logSample, CountedDiskMercatorRadialMesh.subst_affineNode, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, x] using h

private theorem real_read (d w M i : PTm n) : Γ ⊢[PRAAx]
    inst2 realBody i (data d w M) ≐ realTwice (value d (node w M i)) := by
  let x := data d w M
  have hd : Γ ⊢[PRAAx] fstT x ≐ d := fst_pair _ _
  have hw : Γ ⊢[PRAAx] fstT (sndT x) ≐ w :=
    (congrFst (snd_pair d (pairT w M))).eqTrans (fst_pair _ _)
  have hM : Γ ⊢[PRAAx] sndT (sndT x) ≐ M :=
    (congrSnd (snd_pair d (pairT w M))).eqTrans (snd_pair _ _)
  have h : Γ ⊢[PRAAx] realTwice (value (fstT x) (node (fstT (sndT x)) (sndT (sndT x)) i)) ≐
      realTwice (value d (node w M i)) := by
    ipra_congr (realTwice (value (var 0) (node (var 1) (var 2) (var 3))) : PTm 4) with
      [hd, hw, hM, Prf.eqRefl i]
  simpa only [realBody, inst2, CountedDiskMercatorLogCell.subst_realTwice, GaussianFiniteLogarithmPolynomial.subst_value, CountedDiskMercatorRadialMesh.subst_node,
    subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, x] using h

private theorem actual_cell (w M D k p i : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hD : Γ ⊢[PRAAx] le two D) (hi : Γ ⊢[PRAAx] lt i M)
    (hw : Γ ⊢[PRAAx] canonical w) (hb : Γ ⊢[PRAAx] bounded w (pred D) D) : Γ ⊢[PRAAx]
    distanceBounded (inst2 (forward logBody) i (data p w M))
      (inst2 (forward realBody) i (data (degree D k) w M))
      (comparisonError D k p one M) (comparisonDen M k p) := by
  let x := node w M i
  let h := increment w M
  let y := node w M (succ i)
  let d := degree D k
  let a := affineNode w M i
  let b := affineNode w M (succ i)
  have hD₁ := le_trans (Common.one_le_succ _) hD
  have hunit := full_unit_bound w D hD₁ hb
  have xb := node_bound w M i (pred D) D hM hD₁ (le_of_lt hi) hw hb
  have xunit := node_bound w M i one one hM (le_refl _) (le_of_lt hi) hw hunit
  have yunit := node_bound w M (succ i) one one hM (le_refl _) hi hw hunit
  have xlow := affine_lower w M i D hM hD (le_of_lt hi) hw hb
  have ylow := affine_lower w M (succ i) D hM hD hi hw hb
  have xup := affine_upper w M i D hM hD₁ (le_of_lt hi) hw hb
  have yup := affine_upper w M (succ i) D hM hD₁ hi hw hb
  have hstep := bound_congr (.eqRefl _) (.eqRefl _) (one_mul M)
    (increment_bound w M one one hM (le_refl _) hw hunit)
  have ys := node_succ w M i hM
  have bs := affine_succ w M i hM
  have localBound := compare_increment D k p x h one M hD₁ hM (natScale_canonical _ _)
    (increment_canonical w M hM) xlow (lower_congr bs (.eqRefl _) (.eqRefl _) ylow) xb xunit
    (bound_congr ys (.eqRefl _) (.eqRefl _) yunit) hstep xup (bound_congr bs (.eqRefl _) (.eqRefl _) yup)
  have qread : Γ ⊢[PRAAx] logSample p (qadd a h) ≐ logSample p b := by
    ipra_congr (logSample (var 0) (var 1) : PTm 2) with [Prf.eqRefl p, bs.eqSymm]
  have l : Γ ⊢[PRAAx] observed p p (normNum a) (normDen a) (normNum (qadd a h)) (normDen (qadd a h)) ≐
      inst2 (forward logBody) i (data p w M) := by
    rw [forward_at]
    exact qsub_congr (qread.eqTrans (log_read p w M (succ i)).eqSymm) (log_read p w M i).eqSymm
  have pv : Γ ⊢[PRAAx] value d (qadd x h) ≐ value d y := by
    ipra_congr (value (var 0) (var 1) : PTm 2) with [Prf.eqRefl d, ys.eqSymm]
  have right : Γ ⊢[PRAAx] realTwice (qsub (value d (qadd x h)) (value d x)) ≐
      inst2 (forward realBody) i (data d w M) := by
    rw [forward_at]
    have new : Γ ⊢[PRAAx] realTwice (value d (qadd x h)) ≐ realTwice (value d y) := by
      ipra_congr (realTwice (var 0) : PTm 1) with [pv]
    exact (real_twice_sub _ _ (GaussianRationalFiniteSum.sum_canonical sourceTerm d (qadd x h))).eqTrans
      (qsub_congr (new.eqTrans (real_read d w M (succ i)).eqSymm) (real_read d w M i).eqSymm)
  exact distance_congr l right (.eqRefl _) (.eqRefl _) localBound

/-- All sampled cells have a common explicit error. The actual finite
differences telescope to the original scalar logarithm and Mercator
endpoint differences along the encoded radial segment. -/
theorem radial_endpoint_difference (w M D k p : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hD : Γ ⊢[PRAAx] le two D)
    (hw : Γ ⊢[PRAAx] canonical w) (hb : Γ ⊢[PRAAx] bounded w (pred D) D) : Γ ⊢[PRAAx]
    distanceBounded (qsub (logSample p (affineNode w M M)) (logSample p (affineNode w M zero)))
      (qsub (realTwice (value (degree D k) (node w M M))) (realTwice (value (degree D k) (node w M zero))))
      (M*comparisonError D k p one M) (comparisonDen M k p) := by
  let d := degree D k
  let h : Γ.map Fm.shift ⊢[PRAAx] le one (Syn.shift M) := by simpa [Fm.shift, Syn.shift] using hM.shift
  let j : Γ.map Fm.shift ⊢[PRAAx] le two (Syn.shift D) := by simpa [Fm.shift, Syn.shift] using hD.shift
  let c : Γ.map Fm.shift ⊢[PRAAx] canonical (Syn.shift w) := by simpa [Fm.shift, Syn.shift] using hw.shift
  let b : Γ.map Fm.shift ⊢[PRAAx] bounded (Syn.shift w) (pred (Syn.shift D)) (Syn.shift D) := by
    simpa [Fm.shift, Syn.shift] using hb.shift
  have rows : Γ ⊢[PRAAx] termsDistance (forward logBody) (forward realBody) M (data p w M) (data d w M)
      (comparisonError D k p one M) (comparisonDen M k p) := by
    refine .allI (.impI ?_)
    simpa only [d, Syn.shift, subst_data, CountedDiskMercatorCell.subst_degree,
      CountedDiskMercatorLogCell.subst_comparisonError, CountedDiskMercatorLogCell.subst_comparisonDen,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using
      actual_cell (Syn.shift w) (Syn.shift M) (Syn.shift D) (Syn.shift k) (Syn.shift p) (var 0)
        h.wk j.wk Prf.hyp0 c.wk b.wk
  have den : Γ ⊢[PRAAx] le one (comparisonDen M k p) :=
    positive_product _ _ (positive_product _ _ (positive_product _ _ hM hM)
      (positive_product _ _ (unit_positive p) (unit_positive p))) (unit_positive k)
  have out := sum_distance _ _ M (data p w M) (data d w M) _ _ den rows
  exact distance_congr ((forward_sum logBody M (data p w M)).eqTrans
    (qsub_congr (log_read p w M M) (log_read p w M zero)))
    ((forward_sum realBody M (data d w M)).eqTrans (qsub_congr (real_read d w M M) (real_read d w M zero)))
    (.eqRefl _) (.eqRefl _) out


/-- The endpoints are independent of the mesh. This reads the literal
affine and Mercator terms before any later rounding or error payment. -/
theorem original_endpoint_difference (w M D k p : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hD : Γ ⊢[PRAAx] le two D)
    (hw : Γ ⊢[PRAAx] canonical w) (hb : Γ ⊢[PRAAx] bounded w (pred D) D) : Γ ⊢[PRAAx]
    distanceBounded (qsub (logSample p (qadd qone w)) (logSample p qone))
      (qsub (realTwice (value (degree D k) w)) (realTwice (value (degree D k) qzero)))
      (M*comparisonError D k p one M) (comparisonDen M k p) := by
  let d := degree D k
  have left := node_zero (Γ := Γ) w M
  have right := node_end w M hw hM
  have leftAffine : Γ ⊢[PRAAx] affineNode w M zero ≐ qone :=
    (qadd_congr (.eqRefl _) left).eqTrans (GaussianReciprocalHorner.qadd_zero_right _ GaussianRationalSyntheticDivision.qone_canonical)
  have rightAffine : Γ ⊢[PRAAx] affineNode w M M ≐ qadd qone w := qadd_congr (.eqRefl _) right
  have readLog (a b : PTm n) (e : Γ ⊢[PRAAx] a ≐ b) : Γ ⊢[PRAAx] logSample p a ≐ logSample p b := by
    ipra_congr (logSample (var 0) (var 1) : PTm 2) with [Prf.eqRefl p, e]
  have readReal (a b : PTm n) (e : Γ ⊢[PRAAx] a ≐ b) : Γ ⊢[PRAAx]
      realTwice (value d a) ≐ realTwice (value d b) := by
    ipra_congr (realTwice (value (var 0) (var 1)) : PTm 2) with [Prf.eqRefl d, e]
  exact distance_congr (qsub_congr (readLog _ _ rightAffine) (readLog _ _ leftAffine))
    (qsub_congr (readReal _ _ right) (readReal _ _ left)) (.eqRefl _) (.eqRefl _)
    (radial_endpoint_difference w M D k p hM hD hw hb)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskMercatorRadialTelescope
