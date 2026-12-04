import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalChartCoordinates

/-! Read the original signed disk queries in the literal arguments of
the raw Dirichlet evaluator. -/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalRawChart

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (code scale im add re eval_re_code eval_im_code)
open CountedDiskPrincipalBoundaryCoordinates (realNumerator)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_represents)
open GaussianRationalHorner (represents qadd qmul ofGaussian_represents ofGaussian_canonical qadd_represents
  represents_congr represents_rescale canonical_unique qadd_canonical)
open GaussianRationalL1 (rawDen rawGaussian)
open GaussianRationalLinearProduct (add_sub_right)
open GaussianRationalMetric (bounded qsub_canonical qsub_represents)
open GaussianRationalReciprocal (bound_congr bounded_difference_one qone_bounded)
open GaussianRationalSyntheticDivision (qadd_congr qsub_congr qone)
open GaussianReciprocalHorner (qsub_add_cancel)
open GaussianRootAlgebra (equal_refl equal_of_values re_add im_add re_sub im_sub re_scale im_scale)
open GaussianRationalNaturalScale (naturalPoint)
open PrincipalMeanFreePrefix (regularizingFactor)
open PrincipalMeanFreeTable (natural_radius)
open PrincipalRawWeightDefect (chart_coordinate)
open QuarticTaylorBudgets (anchor_positive)
open QuarticTaylorCoefficientProgram (anchor)
open RawCharacterWeightedPhaseAgreement (coordinate displacement ordinate)
open RetainedHorizontalChartCoordinates (bin_chart_readback bin_physical_query_bound)
open RetainedHorizontalContourGeometry (centered)
open RetainedHorizontalWideChart (atPoint binAtPoint diskRadius)
open RetainedLocalEvaluatorAgreement (centeredQuery)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The equal-denominator raw query is the existing centered Gaussian
coordinate, with the same exact signed numerator. -/
theorem raw_query_eq_centered (J x E p r : PTm n) (hE : Γ ⊢[PRAAx] le one E) :
    Γ ⊢[PRAAx] centeredQuery J x E p r E ≐ centered J x E p r := by
  let A := anchor J
  let c := coordinate x E p r E
  let U := radiusNumerator x
  let V := ComplexPhase.numerator p r
  let W := scale E (radiusNumerator A)
  let G := code (⟨x,E*A⟩ : ZT n) (⟨p,r⟩ : ZT n)
  have hraw := qadd_represents _ _ U V E hE (radius_represents x E hE) (ofGaussian_represents V E hE)
  have ha : Γ ⊢[PRAAx] represents (naturalPoint A) W E :=
    represents_congr (natural_radius A).eqSymm (equal_refl _) (one_mul _)
      (represents_rescale _ _ _ _ (radius_represents A one (le_refl one)))
  have he : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (GaussianRootAlgebra.sub (add U V) W) G := by
    apply equal_of_values
    · rw [re_sub,re_add]
      dsimp only [U,V,W,G,radiusNumerator,ComplexPhase.numerator]
      rw [re_scale,eval_re_code,eval_re_code,eval_re_code,eval_re_code]
      simp only [ZT.toZ,ZT.ofNat]
      ipra_simps
      ring
    · rw [im_sub,im_add]
      dsimp only [U,V,W,G,radiusNumerator,ComplexPhase.numerator]
      rw [im_scale,eval_im_code,eval_im_code,eval_im_code,eval_im_code]
      simp only [ZT.toZ,ZT.ofNat]
      ipra_simps
      ring
  exact canonical_unique _ _ _ _ (qsub_canonical c (naturalPoint A)) (ofGaussian_canonical _ _ hE) hE
    (represents_congr (.eqRefl _) he (.eqRefl _) (qsub_represents c (naturalPoint A) (add U V) W E hE hraw ha))
    (ofGaussian_represents G E hE)

private def offset (w : PTm n) : PTm n := qmul diskRadius w

def queryDen (w : PTm n) : PTm n := two*rawDen (offset w)
def queryRe (w : PTm n) : PTm n := two*realNumerator two (offset w)
def queryPos (J w : PTm n) (top : Bool) : PTm n :=
  rawDen (offset w)*(if top then two*J+one else zero)+two*(im (rawGaussian (offset w))).pos
def queryNeg (J w : PTm n) (top : Bool) : PTm n :=
  rawDen (offset w)*(if top then zero else two*J+one)+two*(im (rawGaussian (offset w))).neg

/-- Read a signed bin query in the original raw arguments, keeping the
Taylor anchor fixed at the full report height. -/
theorem bin_query_guards (J j w : PTm n) (top : Bool) (hw : Γ ⊢[PRAAx] bounded w one one) :
    let D := queryDen w
    let x := queryRe w
    let p := queryPos j w top
    let r := queryNeg j w top
    let z := centeredQuery J x D p r D
    Γ ⊢[PRAAx] le one D ⋏ le D (num 32*x) ⋏ (z ≐ binAtPoint J j w top) ⋏
      bounded (coordinate x D p r D) (j+num 5) one ⋏
      bounded (regularizingFactor (anchor J) z) (j+num 6) one := by
  intro D x p r z
  let A := anchor J
  let c := coordinate x D p r D
  let F := regularizingFactor A z
  have read := bin_chart_readback J j w top hw
  have hD : Γ ⊢[PRAAx] le one D := Common.one_le_mul _ _ Common.one_le_two read.andE₁
  have hr : Γ ⊢[PRAAx] le D (num 32*x) := le_congr (.eqRefl _) (by unfold x queryRe offset; ipra_ring)
    (mul_le_mul_left two read.andE₂.andE₁)
  have eq : Γ ⊢[PRAAx] z ≐ binAtPoint J j w top :=
    (raw_query_eq_centered J x D p r hD).eqTrans read.andE₂.andE₂.eqSymm
  have physical : Γ ⊢[PRAAx] qadd (radiusPoint A one) (binAtPoint J j w top) ≐ c :=
    (qadd_congr (natural_radius A).eqSymm eq.eqSymm).eqTrans (add_sub_right _ _ (qadd_canonical _ _))
  have cap := bound_congr physical (.eqRefl _) (.eqRefl _) (bin_physical_query_bound J j w top hw)
  have pole : Γ ⊢[PRAAx] F ≐ GaussianRationalMetric.qsub c qone := (qsub_add_cancel F qone (qadd_canonical _ _)).eqSymm.eqTrans
    (qsub_congr (chart_coordinate A x D p r D z (anchor_positive J) (.eqRefl _)) (.eqRefl _))
  have capF : Γ ⊢[PRAAx] bounded F (j+num 6) one :=
    bound_congr pole.eqSymm (by ipra_ring) (.eqRefl _)
    (bounded_difference_one cap qone_bounded)
  exact .andI hD (.andI hr (.andI eq (.andI cap capF)))

theorem query_guards (J w : PTm n) (top : Bool) (hw : Γ ⊢[PRAAx] bounded w one one) :
    let D := queryDen w
    let x := queryRe w
    let p := queryPos J w top
    let r := queryNeg J w top
    let z := centeredQuery J x D p r D
    Γ ⊢[PRAAx] le one D ⋏ le D (num 32*x) ⋏ (z ≐ atPoint J w top) ⋏
      bounded (coordinate x D p r D) (J+num 5) one ⋏
      bounded (regularizingFactor (anchor J) z) (J+num 6) one :=
  bin_query_guards J J w top hw

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalRawChart
