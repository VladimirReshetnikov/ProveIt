import IPRADerivations.AnalyticNumberTheory.GRH.Certificates.Reports.GeneratedVertexRatioMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Gaussian.GaussianChangedLevelError
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Gaussian.GaussianEulerFactorMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Certificates.Reports.RightGridVertexMargin

/-!
# From the generated inflated product to a divisor sample

Both moduli use their actual scheduled Gaussian arrays. The centered
queries can differ because the two schedules can use different Taylor
centers. The changed-level relation is an error comparison between
the chosen samples and the supplied Euler correction.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.GeneratedChangedLevelMargin

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalMetric (bounded distanceBounded qnormSq qsub squaredTolerance comparison_of_cleared)
open GaussianSampleMarginComparison (selectedMargin)
open RationalArgmin (rationalLE rationalLE_congr transitive)
open RationalIntegerNormalization (normalize normalizeF normalize_at normalize_preserves_value)
open GeneratedExponentTables (block count)
open GeneratedVertexNormSamples (values samples vertexSamples values_length samples_length samples_qnormSq
  samples_zero samples_succ)
open PrincipalRightGridFormula (samplingPrecisionT denominatorT)
open QuadraticRightBoxGrid (centeredVertex)
open RightGridVertexMargin (activeVertexContext liftGrid lift_sampling_precision)
open GeneratedVertexRatioMargin (product storedCap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem sample_read (q J k w i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (length (samples q J k w))) :
    Γ ⊢[PRAAx] qnormSq (entry (values q J k w) i) ≐ entry (samples q J k w) i :=
  samples_qnormSq q J k w i
    (lt_congr (.eqRefl _) ((samples_length q J k w).eqTrans (values_length q J k w).eqSymm) hi)

/-- The margin numerator available after extracting an inflated factor
and leaving a factor four in squared norm to pay for the sample error. -/
def marginNumerator (q J k w A Q : PTm n) : PTm n :=
  (A * A) * pw Q (pred (length (samples q J k w)))

/-- The corresponding denominator after paying the squared-norm caps
on the other inflated samples. -/
def marginDenominator (q J k w B P : PTm n) : PTm n :=
  (B * B) * pw P (pred (length (samples q J k w)))

private theorem reserve (q J k w A B P Q : PTm n) :
    Γ ⊢[PRAAx] selectedMargin (two * A) B P Q (length (samples q J k w)) ≐
      normalize (ZT.ofNat (two * two * marginNumerator q J k w A Q))
        (marginDenominator q J k w B P) := by
  let v := marginDenominator q J k w B P
  have h : Γ ⊢[PRAAx]
      (((two * A) * (two * A)) * pw Q (pred (length (samples q J k w)))) ≐
        two * two * marginNumerator q J k w A Q := by
    unfold marginNumerator
    ipra_ring
  exact (normalize_at _ zero v).eqSymm.eqTrans
    ((congrAp3 normalizeF h (.eqRefl _) (.eqRefl _)).eqTrans (normalize_at _ zero v))

/-- A margin on the common inflated product gives a lower bound at the
actual divisor sample, with explicit budgets for the other factors, the
changed-level sample error, and the correction. The source and target
slot proofs keep the principal and retained packet arrays aligned. -/
theorem divisor_sample_margin (M J k w q J' k' v i j A B P Q E F e : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (length (samples M J k w)))
    (hj : Γ ⊢[PRAAx] lt j (length (samples q J' k' v)))
    (hB : Γ ⊢[PRAAx] le one B) (hP : Γ ⊢[PRAAx] le one P)
    (hQ : Γ ⊢[PRAAx] le one Q) (hE : Γ ⊢[PRAAx] le one E) (hF : Γ ⊢[PRAAx] le one F)
    (hcap : Γ ⊢[PRAAx] storedCap (samples M J k w) P Q)
    (hprod : Γ ⊢[PRAAx] rationalLE (squaredTolerance (two * A) B) (qnormSq (product M J k w)))
    (error : Γ ⊢[PRAAx] rationalLE
      (qnormSq (qsub (entry (values M J k w) i) (qmul (entry (values q J' k' v) j) e)))
      (normalize (ZT.ofNat (marginNumerator M J k w A Q)) (marginDenominator M J k w B P)))
    (correction : Γ ⊢[PRAAx] rationalLE (qnormSq e) (normalize (ZT.ofNat E) F)) :
    Γ ⊢[PRAAx] rationalLE (normalize (ZT.ofNat (marginNumerator M J k w A Q * F))
      (marginDenominator M J k w B P * E)) (entry (samples q J' k' v) j) := by
  have ref := GeneratedVertexRatioMargin.selected_stored_margin M J k w i (two * A) B P Q
    hi hB hP hQ hcap hprod
  have hV : Γ ⊢[PRAAx] le one (marginDenominator M J k w B P) :=
    positive_product _ _ (positive_product _ _ hB hB) (pw_one_le hP _)
  have lower := GaussianEulerFactorMargin.margin_of_approximate_changed_level
    (entry (values q J' k' v) j) (entry (values M J k w) i) e
    (marginNumerator M J k w A Q) (marginDenominator M J k w B P) E F
    hV hE hF (rationalLE_congr (reserve M J k w A B P Q) (sample_read M J k w i hi).eqSymm ref)
    error correction
  exact rationalLE_congr (.eqRefl _) (sample_read q J' k' v j hj) lower

/-- Pay the changed-level error between the actual two scheduled slots
from reference comparisons and a single cleared sampling budget. -/
theorem divisor_sample_error (M J k w q J' k' v i j A B P Q e r₀ z₀ e₀ I L X Y C R K : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hP : Γ ⊢[PRAAx] le one P) (hK : Γ ⊢[PRAAx] le one K)
    (inflatedError : Γ ⊢[PRAAx] distanceBounded (entry (values M J k w) i) r₀ I K)
    (referenceError : Γ ⊢[PRAAx] distanceBounded r₀ (qmul z₀ e₀) L K)
    (divisorError : Γ ⊢[PRAAx] distanceBounded z₀ (entry (values q J' k' v) j) X K)
    (correctionError : Γ ⊢[PRAAx] distanceBounded e₀ e Y K)
    (capCorrection : Γ ⊢[PRAAx] bounded e₀ C one)
    (capDivisor : Γ ⊢[PRAAx] bounded (entry (values q J' k' v) j) R one)
    (budget : Γ ⊢[PRAAx] le
      (marginDenominator M J k w B P * ((I + L + (X * C + R * Y)) * (I + L + (X * C + R * Y))))
      ((K * K) * marginNumerator M J k w A Q)) :
    Γ ⊢[PRAAx] rationalLE
      (qnormSq (qsub (entry (values M J k w) i) (qmul (entry (values q J' k' v) j) e)))
      (normalize (ZT.ofNat (marginNumerator M J k w A Q)) (marginDenominator M J k w B P)) := by
  have hV : Γ ⊢[PRAAx] le one (marginDenominator M J k w B P) :=
    positive_product _ _ (positive_product _ _ hB hB) (pw_one_le hP _)
  exact GaussianChangedLevelError.squared_error_of_budget _ _ _ _ _ _ hK hV
    (GaussianChangedLevelError.changed_level_error _ r₀ z₀ e₀ _ e I L X Y C R K hK
      inflatedError referenceError divisorError correctionError capCorrection capDivisor) budget

/-- A cleared precision budget pays the exact squared threshold of
the stored divisor sample. -/
theorem threshold_of_margin (r U V D : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) (hD : Γ ⊢[PRAAx] le one D)
    (margin : Γ ⊢[PRAAx] rationalLE (normalize (ZT.ofNat U) V) r)
    (budget : Γ ⊢[PRAAx] le V ((D * D) * U)) :
    Γ ⊢[PRAAx] rationalLE (normalize (ZT.ofNat one) (D * D)) r := by
  have hDsq := positive_product _ _ hD hD
  exact transitive (comparison_of_cleared _ _ _ _ _ _ hDsq hV
    (normalize_preserves_value (ZT.ofNat one) (D * D) hDsq) (normalize_preserves_value (ZT.ofNat U) V hV)
    (le_congr (show Γ ⊢[PRAAx] V ≐ V * one by ipra_ring) (mul_comm _ _) budget)) margin

/-- The principal bit follows from thresholds at slot zero of the actual
divisor samples, under the same active vertex guard as the grid. -/
theorem principal_accepts_of_stored_threshold (q J L H D : PTm n)
    (threshold : activeVertexContext q L H D Γ ⊢[PRAAx]
      rationalLE (normalize (ZT.ofNat one) (liftGrid D * liftGrid D))
        (entry (vertexSamples (liftGrid q) (liftGrid J) (samplingPrecisionT (liftGrid D))
          (liftGrid (denominatorT q L H D)) (liftGrid H) (var 1) (var 0)) zero)) :
    Γ ⊢[PRAAx] RightGridAcceptance.principalBit q J L H D ≐ one := by
  refine (RightGridAcceptance.principal_verify q J L H D).iffMpr
    (.allI (.allI (.impI (.impI (.impI ?_)))))
  let S := liftGrid (denominatorT q L H D)
  change activeVertexContext q L H D Γ ⊢[PRAAx]
    PrincipalRightRationalGrid.vertexGuard (liftGrid q) (liftGrid J) (liftGrid (samplingPrecisionT D))
      (liftGrid D) S (liftGrid H) (var 1) (var 0)
  rw [lift_sampling_precision]
  exact rationalLE_congr (.eqRefl _)
    (samples_zero (liftGrid q) (liftGrid J) (samplingPrecisionT (liftGrid D))
      (centeredVertex (liftGrid J) S (liftGrid H) (var 1) (var 0))) threshold

/-- The nonprincipal bit for the actual retained packet follows from the
same threshold on its shifted sample slot at every active vertex. -/
theorem packet_accepts_of_stored_threshold (q J L H D j : PTm n)
    (hj : Γ ⊢[PRAAx] lt j (count q))
    (threshold : activeVertexContext q L H D Γ ⊢[PRAAx]
      rationalLE (normalize (ZT.ofNat one) (liftGrid D * liftGrid D))
        (entry (vertexSamples (liftGrid q) (liftGrid J) (samplingPrecisionT (liftGrid D))
          (liftGrid (denominatorT q L H D)) (liftGrid H) (var 1) (var 0)) (succ (liftGrid j)))) :
    let p := entry (block q) j
    Γ ⊢[PRAAx] RightGridAcceptance.nonprincipalBit (sndT p) q (fstT p) J L H D ≐ one := by
  let p := entry (block q) j
  refine (RightGridAcceptance.nonprincipal_verify (sndT p) q (fstT p) J L H D).iffMpr
    (.allI (.allI (.impI (.impI (.impI ?_)))))
  let S := liftGrid (denominatorT q L H D)
  change activeVertexContext q L H D Γ ⊢[PRAAx]
    NonprincipalExponentRightBox.vertexGuard (liftGrid (sndT p)) (liftGrid q) (liftGrid (fstT p)) (liftGrid J)
      (liftGrid (samplingPrecisionT D)) (liftGrid D) S (liftGrid H) (var 1) (var 0)
  have hp : liftGrid p = entry (block (liftGrid q)) (liftGrid j) := by
    simp only [p, liftGrid, Syn.shift, subst_entry, GeneratedExponentTables.subst_block]
  have hj' : activeVertexContext q L H D Γ ⊢[PRAAx] lt (liftGrid j) (count (liftGrid q)) := by
    simpa only [liftGrid, Syn.shift, GeneratedExponentTables.subst_count]
      using (Order.shift_lt (Order.shift_lt hj)).wk.wk.wk
  have read := samples_succ (Γ := activeVertexContext q L H D Γ) (liftGrid q) (liftGrid J)
    (samplingPrecisionT (liftGrid D)) (centeredVertex (liftGrid J) S (liftGrid H) (var 1) (var 0))
    (liftGrid j) hj'
  have hC : liftGrid (sndT p) = sndT (entry (block (liftGrid q)) (liftGrid j)) := by
    simpa only [liftGrid, Syn.shift, subst_sndT] using congrArg sndT hp
  have hh : liftGrid (fstT p) = fstT (entry (block (liftGrid q)) (liftGrid j)) := by
    simpa only [liftGrid, Syn.shift, subst_fstT] using congrArg fstT hp
  rw [lift_sampling_precision, hC, hh]
  exact rationalLE_congr (.eqRefl _) read threshold

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.GeneratedChangedLevelMargin
