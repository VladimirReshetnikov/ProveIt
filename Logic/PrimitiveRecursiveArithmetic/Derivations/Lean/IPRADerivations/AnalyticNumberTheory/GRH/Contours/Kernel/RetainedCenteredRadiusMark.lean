import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedRadiusMark
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.PolynomialFactors.GaussianRationalLinearProduct

/-! # Select an original boundary-free radius at any rational center -/

set_option autoImplicit false
set_option maxHeartbeats 570000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCenteredRadiusMark

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_length sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length entry_congr)
open GaussianRationalHorner (canonical ofGaussian_canonical)
open GaussianRationalMetric (qsub subst_qsub qsub_canonical)
open GaussianRationalL1 (rawDen subst_rawDen rawGaussian subst_rawGaussian)
open GaussianRationalSyntheticDivision (qsub_congr)
open GaussianRationalLinearProduct (add_sub_right)
open GaussianReciprocalHorner (qsub_add_cancel)
open ComplexLogarithmRemainder (normSq subst_normSq)
open RetainedHorizontalCostDiskMask (center subst_center radiusNumerator radiusDenominator
  clearedDistanceSquare clearedRadiusSquare subst_radiusNumerator subst_radiusDenominator)
open RetainedHorizontalContourGeometry (centered)
open RetainedRadiusMark (radiusMark radius_mark_in_range radius_mark_away)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The original squared-distance comparison, using the supplied center. -/
def distanceSquareAt (c R r : PTm n) : PTm n :=
  radiusDenominator R*radiusDenominator R*normSq (rawGaussian (qsub c r))

def radiusSquareAt (c R a r : PTm n) : PTm n :=
  let A := radiusNumerator R a
  let D := rawDen (qsub c r)
  A*A*(D*D)

ipra_subst distanceSquareAt [subst_radiusDenominator,subst_normSq,subst_rawGaussian,subst_qsub]
ipra_subst radiusSquareAt [subst_radiusNumerator,subst_rawDen,subst_qsub]

private def translatedBody : PTm 2 :=
  qsub (center zero true) (qsub (fstT (var 1)) (entry (sndT (var 1)) (var 0)))

/-- The same root occurrences transferred to the fixed comparison center. -/
def translatedRoots (c R : PTm n) : PTm n :=
  sequence translatedBody (length R) (pairT c R)

ipra_subst translatedRoots [subst_sequence,subst_length,subst_pairT]

theorem translated_length (c R : PTm n) :
    Γ ⊢[PRAAx] length (translatedRoots c R) ≐ length R := sequence_length _ _ _

private theorem translated_entry (c R i : PTm n) (hi : Γ ⊢[PRAAx] lt i (length R)) :
    Γ ⊢[PRAAx] entry (translatedRoots c R) i ≐ qsub (center zero true) (qsub c (entry R i)) := by
  refine (sequence_decode translatedBody hi).eqTrans ?_
  simp only [translatedBody,inst2,subst_qsub,subst_center,PTm.subst_zero,subst_entry,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact qsub_congr (.eqRefl _) (qsub_congr (fst_pair c R) (entry_congr (snd_pair c R) (.eqRefl i)))

theorem translated_difference (c R i : PTm n) (hi : Γ ⊢[PRAAx] lt i (length R)) :
    Γ ⊢[PRAAx] qsub (center zero true) (entry (translatedRoots c R) i) ≐ qsub c (entry R i) := by
  let o : PTm n := center zero true
  let d := qsub c (entry R i)
  have ho : Γ ⊢[PRAAx] canonical o := by
    unfold o center centered
    exact ofGaussian_canonical _ _ Common.one_le_two
  have undo : Γ ⊢[PRAAx] qsub o (qsub o d) ≐ d :=
    (qsub_congr (add_sub_right d o ho).eqSymm (.eqRefl _)).eqTrans
      (qsub_add_cancel d (qsub o d) (qsub_canonical _ _))
  exact (qsub_congr (.eqRefl _) (translated_entry c R i hi)).eqTrans undo

theorem translated_squares (c R a i : PTm n) (hi : Γ ⊢[PRAAx] lt i (length R)) :
    let T := translatedRoots c R
    let r := entry R i
    let t := entry T i
    Γ ⊢[PRAAx] (clearedDistanceSquare zero T t true ≐ distanceSquareAt c R r) ⋏
      (clearedRadiusSquare zero T a t true ≐ radiusSquareAt c R a r) := by
  intro T r t
  have len := translated_length (Γ := Γ) c R
  have d := translated_difference c R i hi
  have norm : Γ ⊢[PRAAx] normSq (rawGaussian (qsub (center zero true) t)) ≐ normSq (rawGaussian (qsub c r)) := by
    ipra_congr (normSq (rawGaussian (var 0)) : PTm 1) with [d] using [subst_normSq,subst_rawGaussian]
  have den : Γ ⊢[PRAAx] rawDen (qsub (center zero true) t) ≐ rawDen (qsub c r) := by
    ipra_congr (rawDen (var 0) : PTm 1) with [d] using [subst_rawDen]
  have scale : Γ ⊢[PRAAx] radiusDenominator T ≐ radiusDenominator R := by
    unfold radiusDenominator
    exact congrMul (.eqRefl _) (congrAdd len (.eqRefl _))
  have numeq : Γ ⊢[PRAAx] radiusNumerator T a ≐ radiusNumerator R a := by
    unfold radiusNumerator
    exact congrAdd (congrAdd (congrMul (.eqRefl _) (congrAdd len (.eqRefl _))) (.eqRefl _)) (.eqRefl _)
  exact .andI (congrMul (congrMul scale scale) norm)
    (congrMul (congrMul numeq numeq) (congrMul den den))

/-- The original bounded search on equally long translated occurrences. -/
def radiusMarkAt (c R : PTm n) : PTm n := radiusMark zero (translatedRoots c R) true

@[simp] theorem subst_radiusMarkAt {m : ℕ} (σ : Fin n → PTm m) (c R : PTm n) :
    Syn.subst σ (radiusMarkAt c R) = radiusMarkAt (Syn.subst σ c) (Syn.subst σ R) := by
  simp only [radiusMarkAt,radiusMark,Search.mu,subst_ap2,subst_length,subst_pairT,
    PTm.subst_succ,PTm.subst_zero,subst_translatedRoots]

theorem radius_mark_at_in_range (c R : PTm n) :
    Γ ⊢[PRAAx] le (radiusMarkAt c R) (length R) :=
  le_congr (.eqRefl _) (translated_length c R) (radius_mark_in_range zero (translatedRoots c R) true)

/-- No original returned occurrence lies on the selected boundary. -/
theorem radius_mark_at_away (c R i : PTm n) (hi : Γ ⊢[PRAAx] lt i (length R)) :
    let r := entry R i
    Γ ⊢[PRAAx] neg (distanceSquareAt c R r ≐ radiusSquareAt c R (radiusMarkAt c R) r) := by
  intro r
  let T := translatedRoots c R
  let a := radiusMarkAt c R
  let E := distanceSquareAt c R r ≐ radiusSquareAt c R a r
  have translated := radius_mark_away zero T i true (lt_congr (.eqRefl _) (translated_length c R).eqSymm hi)
  have squares := translated_squares c R a i hi
  refine .impI (translated.wk.impE (squares.andE₁.wk.eqTrans ?_))
  exact (Prf.hyp0 : E :: Γ ⊢[PRAAx] E).eqTrans squares.andE₂.wk.eqSymm

/-- Specializing the arbitrary-center search to the original end disk
preserves its first mark exactly. -/
theorem original_radius_mark (J R : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] radiusMarkAt (center J top) R ≐ radiusMark J R top := by
  let c := center J top
  let T := translatedRoots c R
  let a := radiusMark J R top
  let b := radiusMarkAt c R
  apply le_antisymm
  · refine RetainedRadiusMark.radius_mark_le_of_away zero T a true ?_
    intro i
    refine .impI ?_
    let E := lt i (length T)
    have h : E :: Γ ⊢[PRAAx] E := Prf.hyp0
    have hi : E :: Γ ⊢[PRAAx] lt i (length R) :=
      lt_congr (.eqRefl i) (translated_length c R) h
    have p := translated_squares c R a i hi
    have absent := radius_mark_away J R i top hi
    refine .impI (absent.wk.impE ?_)
    exact p.andE₁.wk.eqSymm.eqTrans (Prf.hyp0.eqTrans p.andE₂.wk)
  · refine RetainedRadiusMark.radius_mark_le_of_away J R b top ?_
    intro i
    exact .impI (radius_mark_at_away c R i Prf.hyp0)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCenteredRadiusMark
