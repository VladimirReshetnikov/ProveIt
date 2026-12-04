import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorRightStripSplitMargin
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.RootProducts.GaussianRationalRootLogDerivative

/-!
# The logarithmic derivative of the actual returned rational split
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.GaussianTaylorSplitLogDerivative

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianRationalHorner (qmul qadd subst_qadd)
open GaussianRationalReciprocal (reciprocal normNumerator)
open GaussianRationalRootLogDerivative (rootBody rootSum term_at derivative_congr scaled_log_derivative)
open GaussianTaylorSplitCore (status degree returnedPolynomial returnedLead returnedRoots)
open GeneratedExponentTables (block count)
open QuadraticRightBoxGrid (centeredVertex)
open QuadraticTaylorSplit (horizon splitStage)
open GaussianRationalCoefficientScaling (scaled)
open GaussianRationalMetric (qsub)
open GaussianRationalSyntheticDivision (qone qsub_congr)
open QuarticTaylorDiskProgram (translated translated_lookup translated_length)
open QuarticTaylorCoefficientProgram (anchor)
open StandardGaussianFiniteFolds (naturalPoint)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

def logDerivative (P z : PTm n) : PTm n :=
  qmul (GaussianRationalHornerDerivative.evaluate P z) (reciprocal (GaussianRationalHorner.evaluate P z))

/-- The successful split's literal derivative divided by its literal
Horner value equals the sum indexed by its returned root list. -/
theorem returned_log_derivative (S bound t z : PTm n)
    (hs : Γ ⊢[PRAAx] status S bound ≐ one)
    (hn : Γ ⊢[PRAAx] le one (normNumerator (GaussianRationalHorner.evaluate (returnedPolynomial S bound t) z))) :
    Γ ⊢[PRAAx] logDerivative (returnedPolynomial S bound t) z ≐
      rootSum (returnedRoots S bound t) (length (returnedRoots S bound t)) z := by
  let R := returnedRoots S bound t
  let d := degree S bound
  let A := returnedLead S bound t
  let P := returnedPolynomial S bound t
  let C := scaled (GaussianRationalReconstruction.reconstruct R d d) A
  have hm := GaussianTaylorSplitCore.returned_monic_reconstruct S bound t hs
  have e : Γ ⊢[PRAAx] P ≐ C := by
    change Γ ⊢[PRAAx] scaled (GaussianTaylorSplitCore.returnedMonic S bound t) A ≐
      scaled (GaussianRationalReconstruction.reconstruct R d d) A
    ipra_congr (scaled (var 0) (var 1) : PTm 2) with [hm,.eqRefl A]
  have ev := GaussianRationalReconstruction.evaluate_congr e (.eqRefl z)
  have en := le_congr (.eqRefl _) (GaussianRationalProductWitness.normNumerator_congr ev) hn
  have er : Γ ⊢[PRAAx] reciprocal (GaussianRationalHorner.evaluate P z) ≐
      reciprocal (GaussianRationalHorner.evaluate C z) := by
    ipra_congr (reciprocal (var 0) : PTm 1) with [ev]
  have hl : Γ ⊢[PRAAx] length R ≐ d := GaussianTaylorSplitCore.root_count S bound t hs
  have es : Γ ⊢[PRAAx] rootSum R d z ≐ rootSum R (length R) z := by
    ipra_congr (rootSum (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl R,hl.eqSymm,.eqRefl z]
  exact (GaussianRationalSyntheticDivision.qmul_congr (derivative_congr e (.eqRefl z)) er).eqTrans
    ((scaled_log_derivative R d z A en).eqTrans es)

/-- At each original report mesh point on the right strip, the checked
margin discharges the actual quotient denominator condition. -/
theorem retained_right_strip (q ordinal J k S H i j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hS : Γ ⊢[PRAAx] le one S) (hleft : Γ ⊢[PRAAx] le (two*S) i)
    (hright : Γ ⊢[PRAAx] le i (num 4*S)) (hj : Γ ⊢[PRAAx] le j (two*(S*H)))
    (hJ : Γ ⊢[PRAAx] le H (J+num 8)) (hk : Γ ⊢[PRAAx] le (num 550) k)
    (hs : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] NonprincipalExponentTaylorSplit.status (sndT T) q (fstT T) J k ≐ one) :
    let T := entry (block q) ordinal
    let z := centeredVertex J S H i j
    let R := NonprincipalExponentTaylorSplit.roots (sndT T) q (fstT T) J k
    Γ ⊢[PRAAx] logDerivative (RetainedTaylorRightEdgeSplitMargin.buffer q ordinal J k) z ≐
      rootSum R (length R) z := by
  let T := entry (block q) ordinal
  let C := NonprincipalExponentTaylorSplit.source (sndT T) q (fstT T) J (succ k)
  let B := horizon q J (succ k)
  let t := splitStage q J k
  let z := centeredVertex J S H i j
  have htag : Γ ⊢[PRAAx] status C B ≐ one :=
    (GaussianTaylorSplitCore.returned_status C B t).eqSymm.eqTrans hs
  have hr := RetainedTaylorRightStripSplitMargin.split_lower q ordinal J k S H i j
    hq ho hS hleft hright hj hJ hk hs
  exact returned_log_derivative C B t z htag
    (GaussianRationalLowerBounds.norm_positive _ one (num 8) (le_refl one) (Common.one_le_succ (num 7)) hr)


private theorem difference_unchanged (z r a : PTm n) :
    Γ ⊢[PRAAx] qsub (qadd z a) (qadd r a) ≐ qsub z r := by
  have h := qsub_congr (Γ := Γ) (GaussianRationalSumAlgebra.contextual_unit z a).eqSymm
    (GaussianRationalSumAlgebra.contextual_unit r a).eqSymm
  exact h.eqTrans ((GaussianRationalHornerPerturbation.affine_difference z r a a qone).eqTrans
    ((GaussianRationalSyntheticDivision.qadd_congr
      (GaussianReciprocalHorner.qmul_one_right _ (GaussianRationalMetric.qsub_canonical _ _))
      (GaussianCoefficientNormOrder.qsub_self a)).eqTrans
        (GaussianRationalLinearProduct.qadd_zero_right _ (GaussianRationalMetric.qsub_canonical _ _))))

/-- Translating the actual root list and the query by the same report
anchor leaves the literal reciprocal sum unchanged. -/
theorem translated_root_sum (R z a : PTm n) :
    Γ ⊢[PRAAx] rootSum R (length R) z ≐
      rootSum (translated R a) (length (translated R a)) (qadd z (naturalPoint a)) := by
  have es : Γ ⊢[PRAAx] rootSum R (length R) z ≐
      rootSum (translated R a) (length R) (qadd z (naturalPoint a)) := by
    refine GaussianRationalFiniteSum.sum_congr_bounded rootBody rootBody (length R) (pairT R z)
      (pairT (translated R a) (qadd z (naturalPoint a))) (.allI (.impI ?_))
    let shift (x : PTm n) := Syn.shift x
    let i : PTm (n+1) := var 0
    let Δ := lt i (length (shift R)) :: Γ.map Fm.shift
    have he : Δ ⊢[PRAAx] qsub (qadd (shift z) (naturalPoint (shift a)))
        (entry (translated (shift R) (shift a)) i) ≐ qsub (shift z) (entry (shift R) i) :=
      (qsub_congr (.eqRefl _) (translated_lookup (shift R) (shift a) i Prf.hyp0)).eqTrans
        (difference_unchanged (shift z) (entry (shift R) i) (naturalPoint (shift a)))
    have eh : Δ ⊢[PRAAx] reciprocal (qsub (qadd (shift z) (naturalPoint (shift a)))
        (entry (translated (shift R) (shift a)) i)) ≐ reciprocal (qsub (shift z) (entry (shift R) i)) := by
      ipra_congr (reciprocal (var 0) : PTm 1) with [he]
    have et := (term_at (Γ := Δ) (shift R) (shift z) i).eqTrans
      (eh.eqSymm.eqTrans (term_at (translated (shift R) (shift a))
        (qadd (shift z) (naturalPoint (shift a))) i).eqSymm)
    simpa only [GaussianRationalFiniteSum.termsEqual,shift,Δ,i,Syn.shift,subst_pairT,subst_qadd,subst_length,
      QuarticTaylorDiskProgram.subst_translated,StandardGaussianFiniteFolds.naturalPoint,
      GaussianRationalHorner.subst_ofGaussian,ComplexLogarithmRemainder.subst_code,
      ZT.subst,ZT.ofNat,ConciseIPRA.PTm.subst_zero,ConciseIPRA.PTm.subst_succ] using et
  refine es.eqTrans ?_
  ipra_congr (rootSum (var 0) (var 1) (var 2) : PTm 3)
    with [.eqRefl (translated R a),(translated_length R a).eqSymm,.eqRefl _]

/-- The right-strip logarithmic derivative can consume the root list in
the report output directly at the translated query. -/
theorem retained_right_strip_report_roots (q ordinal J k S H i j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hS : Γ ⊢[PRAAx] le one S) (hleft : Γ ⊢[PRAAx] le (two*S) i)
    (hright : Γ ⊢[PRAAx] le i (num 4*S)) (hj : Γ ⊢[PRAAx] le j (two*(S*H)))
    (hJ : Γ ⊢[PRAAx] le H (J+num 8)) (hk : Γ ⊢[PRAAx] le (num 550) k)
    (hs : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] NonprincipalExponentTaylorSplit.status (sndT T) q (fstT T) J k ≐ one) :
    let T := entry (block q) ordinal
    let z := centeredVertex J S H i j
    let R := NonprincipalExponentTaylorSplit.reportRoots (sndT T) q (fstT T) J k
    Γ ⊢[PRAAx] logDerivative (RetainedTaylorRightEdgeSplitMargin.buffer q ordinal J k) z ≐
      rootSum R (length R) (qadd z (naturalPoint (anchor J))) :=
  (retained_right_strip q ordinal J k S H i j hq ho hS hleft hright hj hJ hk hs).eqTrans
    (translated_root_sum _ _ (anchor J))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.GaussianTaylorSplitLogDerivative
