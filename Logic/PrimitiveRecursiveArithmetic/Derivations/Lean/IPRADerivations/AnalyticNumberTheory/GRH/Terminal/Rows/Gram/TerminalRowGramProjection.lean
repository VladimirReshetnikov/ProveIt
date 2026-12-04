import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.TerminalRowWeightedGram
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalConjugationFiniteOperations

/-!
# Weighted column projection for the terminal Gram table

The inner products are the original finite sums with the original natural row
weights. The projection acts on Gaussian rational codes before any passage
to completed scalars.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowGramProjection

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianRationalFiniteSum (sum subst_sum multiplyBody multiply_body_at)
open GaussianRationalConjugation (point subst_point point_congr point_mul point_add point_zero point_involution_canonical
  point_represents point_canonical)
open GaussianRationalConjugationFiniteOperations (point_sum pointBody point_body_at)
open GaussianRationalHorner (qadd qmul qzero subst_qadd subst_qmul canonical_unique ofGaussian_canonical
  represents_congr)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint natural_point_represents)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalPowerAlgebra (qmul_commutative qmul_shuffle)
open GaussianReciprocalHorner (qmul_associative)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open TerminalRowWeightedGram (weightedGram weighted_gram_at)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def dotBody (w f g : PTm 2) : PTm 2 := qmul (qmul (naturalPoint w) (point f)) g

theorem dot_body_at (w f g : PTm 2) (r x : PTm n) :
    inst2 (dotBody w f g) r x =
      qmul (qmul (naturalPoint (inst2 w r x)) (point (inst2 f r x))) (inst2 g r x) := by
  simp only [inst2, dotBody, subst_qmul, subst_naturalPoint, subst_point]

/-- The weighted Hermitian product of two coded streams with one common data word. -/
def dot (w f g : PTm 2) (b x : PTm n) : PTm n := sum (dotBody w f g) b x

ipra_subst dot [subst_sum]

/-- The row-weight stream used by the actual Gram. -/
def gramWeight (w : PTm 2) : PTm 2 := inst2 w (var 0) (fstT (sndT (var 1)))

/-- The first column stream from the actual Gram data word. -/
def leftColumn : PTm 2 := cell (fstT (var 1)) (var 0) (fstT (sndT (sndT (var 1))))

/-- The second column stream from the actual Gram data word. -/
def rightColumn : PTm 2 := cell (fstT (var 1)) (var 0) (sndT (sndT (sndT (var 1))))

/-- The weighted product reads the existing Gram entry, with its existing column and row data. -/
theorem original_weighted_gram_entry (w : PTm 2) (A b N x : PTm n) {i j : PTm n}
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (weightedGram w A b N x) i j ≐
      dot (gramWeight w) leftColumn rightColumn b (pairT A (pairT x (pairT i j))) :=
  weighted_gram_at w A b N x hi hj

private theorem point_natural (a : PTm n) :
    Γ ⊢[PRAAx] point (naturalPoint a) ≐ naturalPoint a := by
  open ComplexLogarithmRemainder (scale oneCode) in
  open GaussianRootAlgebra (equal_of_values re_scale im_scale re_one im_one) in
  open GaussianRationalReciprocal (re_conjugate im_conjugate) in
  apply canonical_unique _ _ (scale a oneCode) one (point_canonical _)
    (ofGaussian_canonical _ _ (le_refl _)) (le_refl _) _ (natural_point_represents a)
  apply represents_congr (.eqRefl _) _ (.eqRefl _)
    (point_represents _ _ _ (le_refl _) (natural_point_represents a))
  apply equal_of_values
  · simp only [re_conjugate, re_scale, re_one]
  · simp only [im_conjugate, im_scale, im_one]
    ring

private theorem point_involution_after_mul (a f : PTm n) :
    Γ ⊢[PRAAx] qmul a (point (point f)) ≐ qmul a f := by
  -- A raw input and its canonical recoding have the same value under multiplication.
  let C := qadd qzero f
  have hc := GaussianRationalHorner.qadd_canonical (Γ := Γ) qzero f
  have h := point_involution_canonical C hc
  have pf : Γ ⊢[PRAAx] point C ≐ point f :=
    (point_add qzero f).eqTrans ((qadd_congr point_zero (.eqRefl _)).eqTrans
      (GaussianRationalSyntheticDivision.qzero_add _ (point_canonical _)))
  exact (qmul_congr (.eqRefl _) ((point_congr pf).eqSymm.eqTrans h)).eqTrans
    ((qmul_add a qzero f).eqTrans
      ((qadd_congr (GaussianRationalSyntheticDivision.qmul_zero_right a) (.eqRefl _)).eqTrans
        (GaussianRationalSyntheticDivision.qzero_add _ (GaussianRationalHorner.qmul_canonical _ _))))

private theorem point_dot_term (weight a b : PTm n) :
    Γ ⊢[PRAAx] point (qmul (qmul (naturalPoint weight) (point a)) b) ≐
      qmul (qmul (naturalPoint weight) (point b)) a := by
  exact (point_mul _ _).eqTrans
    ((qmul_congr ((point_mul _ _).eqTrans (qmul_congr (point_natural weight) (.eqRefl _)))
      (.eqRefl _)).eqTrans
      ((qmul_congr (point_involution_after_mul (naturalPoint weight) a) (.eqRefl _)).eqTrans
        ((qmul_associative _ _ _).eqTrans
          ((qmul_congr (.eqRefl _) (qmul_commutative a (point b))).eqTrans
            (qmul_associative _ _ _).eqSymm))))

/-- Swapping columns conjugates the weighted inner product, including raw input codes. -/
theorem dot_conjugate (w f g : PTm 2) (b x : PTm n) :
    Γ ⊢[PRAAx] point (dot w f g b x) ≐ dot w g f b x := by
  refine (point_sum _ b x).eqTrans (GaussianRationalFiniteSum.sum_congr_bounded _ _ b x x (.allI (.impI ?_)))
  change _ ⊢[PRAAx] inst2 (pointBody (dotBody w f g)) (var 0) (Syn.shift x) ≐
    inst2 (dotBody w g f) (var 0) (Syn.shift x)
  rw [point_body_at, dot_body_at, dot_body_at]
  exact point_dot_term _ _ _

/-- A diagonal cell of the weighted inner product is fixed by conjugation. -/
theorem dot_diagonal_real (w f : PTm 2) (b x : PTm n) :
    Γ ⊢[PRAAx] point (dot w f f b x) ≐ dot w f f b x :=
  dot_conjugate w f f b x

/-- The weighted inner product distributes over addition in its second column. -/
theorem dot_add_right (w f g h : PTm 2) (b x : PTm n) :
    Γ ⊢[PRAAx] dot w f (GaussianRationalFiniteSum.addBody g h) b x ≐ qadd (dot w f g b x) (dot w f h b x) := by
  refine (GaussianRationalFiniteSum.sum_congr_bounded _ _ b x x (.allI (.impI ?_))).eqTrans
    (GaussianRationalFiniteSum.sum_add (dotBody w f g) (dotBody w f h) b x)
  change _ ⊢[PRAAx] inst2 (dotBody w f (GaussianRationalFiniteSum.addBody g h)) (var 0) (Syn.shift x) ≐
    inst2 (GaussianRationalFiniteSum.addBody (dotBody w f g) (dotBody w f h)) (var 0) (Syn.shift x)
  simp only [dot_body_at, GaussianRationalFiniteSum.inst2_addBody]
  exact qmul_add _ _ _

/-- The weighted inner product also distributes over addition in its first column. -/
theorem dot_add_left (w f g h : PTm 2) (b x : PTm n) :
    Γ ⊢[PRAAx] dot w (GaussianRationalFiniteSum.addBody f g) h b x ≐
      qadd (dot w f h b x) (dot w g h b x) := by
  exact (dot_conjugate w h (GaussianRationalFiniteSum.addBody f g) b x).eqSymm.eqTrans
    ((point_congr (dot_add_right w h f g b x)).eqTrans
      ((point_add _ _).eqTrans (qadd_congr (dot_conjugate w h f b x) (dot_conjugate w h g b x))))

private theorem dot_canonical (w f g : PTm 2) (b x : PTm n) :
    Γ ⊢[PRAAx] GaussianRationalHorner.canonical (dot w f g b x) :=
  GaussianRationalFiniteSum.sum_canonical _ b x

/-- Orthogonal columns have exactly additive sum-of-squares norms at the original weights. -/
theorem dot_orthogonal_sum_norm (w f g : PTm 2) (b x : PTm n)
    (h : Γ ⊢[PRAAx] dot w f g b x ≐ qzero) :
    Γ ⊢[PRAAx] dot w (GaussianRationalFiniteSum.addBody f g)
      (GaussianRationalFiniteSum.addBody f g) b x ≐
      qadd (dot w f f b x) (dot w g g b x) := by
  have h' := (dot_conjugate w f g b x).eqSymm.eqTrans ((point_congr h).eqTrans point_zero)
  refine (dot_add_left w f g (GaussianRationalFiniteSum.addBody f g) b x).eqTrans
    (qadd_congr ?_ ?_)
  · exact (dot_add_right w f f g b x).eqTrans
      ((qadd_congr (.eqRefl _) h).eqTrans (GaussianReciprocalHorner.qadd_zero_right _ (dot_canonical _ _ _ _ _)))
  · exact (dot_add_right w g f g b x).eqTrans
      ((qadd_congr h' (.eqRefl _)).eqTrans (GaussianRationalSyntheticDivision.qzero_add _ (dot_canonical _ _ _ _ _)))


/-- A row stream read with an unused parameter paired in front of its original data. -/
def withParameter (f : PTm 2) : PTm 2 := inst2 f (var 0) (sndT (var 1))

theorem with_parameter_at (f : PTm 2) (i a x : PTm n) :
    Γ ⊢[PRAAx] inst2 (withParameter f) i (pairT a x) ≐ inst2 f i x := by
  have e : Syn.subst ![i, pairT a x] (Syn.subst ![var 0, sndT (var 1)] f) =
      inst2 f i (sndT (pairT a x)) := by
    simp only [inst2, Syn.subst_subst]
    congr 1
    funext j
    fin_cases j <;> simp
  simpa only [withParameter, inst2, e] using
    (congrInst2 f (.eqRefl i) (snd_pair a x) :
      Γ ⊢[PRAAx] inst2 f i (sndT (pairT a x)) ≐ inst2 f i x)

private theorem lifted_left_factor (w f : PTm 2) (i a x : PTm n) :
    Γ ⊢[PRAAx] qmul (naturalPoint (inst2 (withParameter w) i (pairT a x)))
      (point (inst2 (withParameter f) i (pairT a x))) ≐
      qmul (naturalPoint (inst2 w i x)) (point (inst2 f i x)) := by
  apply qmul_congr _ (point_congr (with_parameter_at f i a x))
  ipra_congr (naturalPoint (var 0) : PTm 1) with [with_parameter_at w i a x]
    using [subst_naturalPoint]

/-- The weighted product ignores an unused parameter in the data word. -/
theorem dot_with_parameter (w f g : PTm 2) (b a x : PTm n) :
    Γ ⊢[PRAAx] dot (withParameter w) (withParameter f) (withParameter g) b (pairT a x) ≐
      dot w f g b x := by
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ b (pairT a x) x (.allI (.impI ?_))
  simp only [Syn.shift, subst_pairT]
  rw [dot_body_at, dot_body_at]
  exact qmul_congr (lifted_left_factor w f (var 0) (Syn.shift a) (Syn.shift x))
    (with_parameter_at g (var 0) (Syn.shift a) (Syn.shift x))

/-- A scalar pulled from the data word can be taken out of the second column. -/
theorem dot_scale_right (w f g : PTm 2) (b a x : PTm n) :
    Γ ⊢[PRAAx] dot (withParameter w) (withParameter f) (multiplyBody g) b (pairT a x) ≐
      qmul a (dot w f g b x) := by
  refine (GaussianRationalFiniteSum.sum_congr_bounded _ _ b (pairT a x) (pairT a x)
    (.allI (.impI ?_))).eqTrans (GaussianRationalFiniteSum.sum_multiply (dotBody w f g) a b x)
  simp only [Syn.shift, subst_pairT]
  rw [dot_body_at]
  let i : PTm (n + 1) := var 0
  let a' := Syn.shift a
  let x' := Syn.shift x
  refine (qmul_congr (lifted_left_factor w f i a' x') (multiply_body_at g a' i x')).eqTrans ?_
  have read := multiply_body_at (Γ := lt (var 0) (Syn.shift b) :: Γ.map Fm.shift) (dotBody w f g) a' i x'
  rw [dot_body_at] at read
  refine (qmul_associative _ _ _).eqSymm.eqTrans ?_
  exact (qmul_congr (qmul_commutative _ _) (.eqRefl _)).eqTrans
    ((qmul_associative _ _ _).eqTrans read.eqSymm)

private theorem dot_scale_both (w f g : PTm 2) (b a x : PTm n) :
    Γ ⊢[PRAAx] dot (withParameter w) (multiplyBody f) (multiplyBody g) b (pairT a x) ≐
      qmul (qmul (point a) a) (dot w f g b x) := by
  let scale := qmul (point a) a
  refine (GaussianRationalFiniteSum.sum_congr_bounded _ _ b (pairT a x) (pairT scale x)
    (.allI (.impI ?_))).eqTrans (GaussianRationalFiniteSum.sum_multiply (dotBody w f g) scale b x)
  simp only [scale, Syn.shift, subst_pairT, subst_qmul, subst_point]
  rw [dot_body_at]
  let i : PTm (n + 1) := var 0
  let a' := Syn.shift a
  let x' := Syn.shift x
  let Δ := lt (var 0) (Syn.shift b) :: Γ.map Fm.shift
  let wt := naturalPoint (inst2 w i x')
  let fst := point (inst2 f i x')
  let snd := inst2 g i x'
  have hw : Δ ⊢[PRAAx] naturalPoint (inst2 (withParameter w) i (pairT a' x')) ≐ wt := by
    ipra_congr (naturalPoint (var 0) : PTm 1) with [with_parameter_at w i a' x']
      using [subst_naturalPoint]
  have left := (point_congr (multiply_body_at (Γ := Δ) f a' i x')).eqTrans
    (point_mul a' (inst2 f i x'))
  have right := multiply_body_at (Γ := Δ) g a' i x'
  have factor : Δ ⊢[PRAAx] qmul wt (qmul (point a') fst) ≐ qmul (point a') (qmul wt fst) :=
    (qmul_associative _ _ _).eqSymm.eqTrans
      ((qmul_congr (qmul_commutative _ _) (.eqRefl _)).eqTrans (qmul_associative _ _ _))
  have read := multiply_body_at (Γ := Δ) (dotBody w f g) (qmul (point a') a') i x'
  rw [dot_body_at] at read
  exact (qmul_congr (qmul_congr hw left) right).eqTrans
    ((qmul_congr factor (.eqRefl _)).eqTrans ((qmul_shuffle (point a') (qmul wt fst) a' snd).eqTrans read.eqSymm))


/-- The coded stream with the indicated two scalar multiples of columns added. -/
def columnCombination (f g : PTm 2) : PTm 2 :=
  GaussianRationalFiniteSum.addBody (multiplyBody (withParameter f)) (withParameter (multiplyBody g))

/-- Both coefficients are read from one data word in the right-column combination. -/
theorem dot_combination_right (w h f g : PTm 2) (b a c x : PTm n) :
    Γ ⊢[PRAAx] dot (withParameter (withParameter w)) (withParameter (withParameter h))
      (columnCombination f g) b (pairT a (pairT c x)) ≐
        qadd (qmul a (dot w h f b x)) (qmul c (dot w h g b x)) := by
  refine (dot_add_right _ _ _ _ b _).eqTrans (qadd_congr ?_ ?_)
  · exact (dot_scale_right (withParameter w) (withParameter h) (withParameter f) b a
      (pairT c x)).eqTrans (qmul_congr (.eqRefl _) (dot_with_parameter w h f b c x))
  · exact (dot_with_parameter (withParameter w) (withParameter h) (multiplyBody g) b a
      (pairT c x)).eqTrans (dot_scale_right w h g b c x)

open GaussianRationalMetric (qnegative)
open GaussianCoefficientNormOrder (qsub_self)

/-- The actual division-free pivot residual uses the original diagonal and mixed products. -/
def residualData (w u v : PTm 2) (b x : PTm n) : PTm n :=
  pairT (dot w u u b x) (pairT (qnegative (dot w u v b x)) x)

/-- Clearing the pivot denominator makes the residual orthogonal without a nonzero assumption. -/
theorem dot_projection_orthogonal (w u v : PTm 2) (b x : PTm n) :
    Γ ⊢[PRAAx] dot (withParameter (withParameter w)) (withParameter (withParameter u))
      (columnCombination v u) b (residualData w u v b x) ≐ qzero := by
  let d := dot w u u b x
  let a := dot w u v b x
  refine (dot_combination_right w u v u b d (qnegative a) x).eqTrans ?_
  exact (qadd_congr (.eqRefl _) (qmul_commutative (qnegative a) d)).eqTrans
    ((qmul_add d a (qnegative a)).eqSymm.eqTrans
      ((qmul_congr (.eqRefl _) (qsub_self a)).eqTrans
        (GaussianRationalSyntheticDivision.qmul_zero_right d)))


theorem column_combination_at (f g : PTm 2) (r a c x : PTm n) :
    Γ ⊢[PRAAx] inst2 (columnCombination f g) r (pairT a (pairT c x)) ≐
      qadd (qmul a (inst2 f r x)) (qmul c (inst2 g r x)) := by
  simp only [columnCombination, GaussianRationalFiniteSum.inst2_addBody]
  apply qadd_congr
  · exact (multiply_body_at (withParameter f) a r (pairT c x)).eqTrans
      (qmul_congr (.eqRefl _) (with_parameter_at f r c x))
  · exact (with_parameter_at (multiplyBody g) r a (pairT c x)).eqTrans
      (multiply_body_at g c r x)

private theorem squared_product_congr (w f g : PTm 2) (b x : PTm n)
    (h : Γ ⊢[PRAAx] GaussianRationalFiniteSum.termsEqual f g b x x) :
    Γ ⊢[PRAAx] dot w f f b x ≐ dot w g g b x := by
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ b x x (.allI (.impI ?_))
  have hs : Γ.map Fm.shift ⊢[PRAAx]
      GaussianRationalFiniteSum.termsEqual f g (Syn.shift b) (Syn.shift x) (Syn.shift x) := by
    simpa only [Fm.shift, GaussianRationalFiniteSum.subst_termsEqual, Syn.shift] using h.shift
  have read := GaussianRationalFiniteSum.term_equal_at f g _ _ _ (var 0) hs.wk Prf.hyp0
  simp only [dot_body_at]
  exact qmul_congr (qmul_congr (.eqRefl _) (point_congr read)) read

private theorem combined_projection_row (u v : PTm 2) (r d a x : PTm n) :
    Γ ⊢[PRAAx] inst2 (GaussianRationalFiniteSum.addBody (withParameter (columnCombination v u))
      (multiplyBody (withParameter (withParameter u)))) r (pairT a (pairT d (pairT (qnegative a) x))) ≐
      inst2 (withParameter (multiplyBody (withParameter v))) r (pairT a (pairT d (pairT (qnegative a) x))) := by
  let z := pairT (qnegative a) x
  let u₀ := inst2 u r x
  let v₀ := inst2 v r x
  have residual := (with_parameter_at (Γ := Γ) (columnCombination v u) r a (pairT d z)).eqTrans
    (column_combination_at v u r d (qnegative a) x)
  have parallel := (multiply_body_at (Γ := Γ) (withParameter (withParameter u)) a r (pairT d z)).eqTrans
    (qmul_congr (.eqRefl _) ((with_parameter_at (withParameter u) r d z).eqTrans
      (with_parameter_at u r (qnegative a) x)))
  have scaled := (with_parameter_at (Γ := Γ) (multiplyBody (withParameter v)) r a (pairT d z)).eqTrans
    ((multiply_body_at (withParameter v) d r z).eqTrans
      (qmul_congr (.eqRefl _) (with_parameter_at v r (qnegative a) x)))
  have cancel : Γ ⊢[PRAAx] qadd (qmul (qnegative a) u₀) (qmul a u₀) ≐ qzero :=
    (qadd_congr (qmul_commutative _ _) (qmul_commutative _ _)).eqTrans
      ((qmul_add u₀ (qnegative a) a).eqSymm.eqTrans
        ((qmul_congr (.eqRefl _) ((GaussianReciprocalHorner.qadd_commutative _ _).eqTrans
          (qsub_self a))).eqTrans (GaussianRationalSyntheticDivision.qmul_zero_right u₀)))
  simp only [GaussianRationalFiniteSum.inst2_addBody]
  exact (qadd_congr residual parallel).eqTrans
    ((GaussianRationalSumAlgebra.qadd_associative (qmul d v₀) (qmul (qnegative a) u₀) (qmul a u₀)).eqTrans
      ((qadd_congr (.eqRefl _) cancel).eqTrans
        ((GaussianReciprocalHorner.qadd_zero_right _ (GaussianRationalHorner.qmul_canonical _ _)).eqTrans
          scaled.eqSymm)))

/-- The squared norm removed by one cleared projection is exactly the pivot times the squared
modulus of the original mixed inner product. -/
theorem dot_projection_squared_norm (w u v : PTm 2) (b x : PTm n) :
    Γ ⊢[PRAAx] qadd
      (dot (withParameter (withParameter w)) (columnCombination v u) (columnCombination v u) b
        (residualData w u v b x))
      (qmul (qmul (point (dot w u v b x)) (dot w u v b x)) (dot w u u b x)) ≐
      qmul (qmul (dot w u u b x) (dot w u u b x)) (dot w v v b x) := by
  let d := dot w u u b x
  let a := dot w u v b x
  let z := pairT (qnegative a) x
  let data := residualData w u v b x
  let lifted := pairT a data
  let w₂ := withParameter (withParameter w)
  let u₂ := withParameter (withParameter u)
  let r₀ := columnCombination v u
  let r := withParameter r₀
  let s := multiplyBody u₂
  let p := withParameter (multiplyBody (withParameter v))
  let W := withParameter w₂
  have orth := (dot_conjugate (Γ := Γ) w₂ u₂ r₀ b data).eqSymm.eqTrans
    ((point_congr (dot_projection_orthogonal w u v b x)).eqTrans point_zero)
  have orthScaled : Γ ⊢[PRAAx] dot W r s b lifted ≐ qzero :=
    (dot_scale_right w₂ r₀ u₂ b a data).eqTrans
      ((qmul_congr (.eqRefl _) orth).eqTrans (GaussianRationalSyntheticDivision.qmul_zero_right a))
  have normResidual := dot_with_parameter (Γ := Γ) w₂ r₀ r₀ b a data
  have normParallel : Γ ⊢[PRAAx] dot W s s b lifted ≐ qmul (qmul (point a) a) d :=
    (dot_scale_both w₂ u₂ u₂ b a data).eqTrans
      (qmul_congr (.eqRefl _) ((dot_with_parameter (withParameter w) (withParameter u)
        (withParameter u) b d z).eqTrans (dot_with_parameter w u u b (qnegative a) x)))
  have normScaled : Γ ⊢[PRAAx] dot W p p b lifted ≐
      qmul (qmul d d) (dot w v v b x) := by
    refine (dot_with_parameter w₂ (multiplyBody (withParameter v))
      (multiplyBody (withParameter v)) b a data).eqTrans ?_
    exact (dot_scale_both (withParameter w) (withParameter v) (withParameter v) b d z).eqTrans
      (qmul_congr (qmul_congr (dot_diagonal_real w u b x) (.eqRefl _))
        (dot_with_parameter w v v b (qnegative a) x))
  have reassemble : Γ ⊢[PRAAx] GaussianRationalFiniteSum.termsEqual
      (GaussianRationalFiniteSum.addBody r s) p b lifted lifted := by
    refine .allI (.impI ?_)
    change _ ⊢[PRAAx] inst2 (GaussianRationalFiniteSum.addBody r s) (var 0) (Syn.shift lifted) ≐
      inst2 p (var 0) (Syn.shift lifted)
    simpa only [p, r, s, r₀, u₂, lifted, data, residualData, a, d, Syn.shift, subst_pairT, subst_dot,
      GaussianRationalMetric.subst_qnegative] using
      (combined_projection_row u v (var 0) (Syn.shift d) (Syn.shift a) (Syn.shift x))
  exact (qadd_congr normResidual.eqSymm normParallel.eqSymm).eqTrans
    ((dot_orthogonal_sum_norm W r s b lifted orthScaled).eqSymm.eqTrans
      ((squared_product_congr W (GaussianRationalFiniteSum.addBody r s) p b lifted reassemble).eqTrans normScaled))


theorem gram_weight_at (w : PTm 2) (A x i j r : PTm n) :
    Γ ⊢[PRAAx] inst2 (gramWeight w) r (pairT A (pairT x (pairT i j))) ≐ inst2 w r x := by
  let z := pairT A (pairT x (pairT i j))
  have read : inst2 (gramWeight w) r z = inst2 w r (fstT (sndT z)) := by
    simp only [gramWeight, inst2, Syn.subst_subst]
    congr 1
    funext k
    fin_cases k <;> simp [subst_fstT, subst_sndT]
  change Γ ⊢[PRAAx] inst2 (gramWeight w) r z ≐ inst2 w r x
  rw [read]
  exact congrInst2 w (.eqRefl _) ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _))

theorem left_column_at (A x i j r : PTm n) :
    Γ ⊢[PRAAx] inst2 leftColumn r (pairT A (pairT x (pairT i j))) ≐ cell A r i := by
  simp only [leftColumn, inst2, subst_cell, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have tail := (congrSnd (snd_pair (Γ := Γ) A (pairT x (pairT i j)))).eqTrans (snd_pair _ _)
  ipra_congr (cell (var 0) (var 1) (var 2) : PTm 3)
    with [fst_pair _ _, .eqRefl r, (congrFst tail).eqTrans (fst_pair _ _)] using [subst_cell]

theorem right_column_at (A x i j r : PTm n) :
    Γ ⊢[PRAAx] inst2 rightColumn r (pairT A (pairT x (pairT i j))) ≐ cell A r j := by
  simp only [rightColumn, inst2, subst_cell, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have tail := (congrSnd (snd_pair (Γ := Γ) A (pairT x (pairT i j)))).eqTrans (snd_pair _ _)
  ipra_congr (cell (var 0) (var 1) (var 2) : PTm 3)
    with [fst_pair _ _, .eqRefl r, (congrSnd tail).eqTrans (snd_pair _ _)] using [subst_cell]

private theorem original_selected_diagonal (w : PTm 2) (A b N x i j : PTm n) (other : Bool)
    (hk : Γ ⊢[PRAAx] lt (if other then j else i) N) :
    let k := if other then j else i
    let f := if other then rightColumn else leftColumn
    Γ ⊢[PRAAx] cell (weightedGram w A b N x) k k ≐
      dot (gramWeight w) f f b (pairT A (pairT x (pairT i j))) := by
  intro k f
  refine (original_weighted_gram_entry w A b N x hk hk).eqTrans
    (GaussianRationalFiniteSum.sum_congr_bounded _ _ b _ _ (.allI (.impI ?_)))
  simp only [Syn.shift, subst_pairT]
  rw [dot_body_at, dot_body_at]
  let Δ := lt (var 0) (Syn.shift b) :: Γ.map Fm.shift
  let A' := Syn.shift A
  let x' := Syn.shift x
  let i' := Syn.shift i
  let j' := Syn.shift j
  let k' := Syn.shift k
  let r : PTm (n + 1) := var 0
  have selected : Δ ⊢[PRAAx] inst2 f r (pairT A' (pairT x' (pairT i' j'))) ≐ cell A' r k' := by
    cases other
    · exact left_column_at A' x' i' j' r
    · exact right_column_at A' x' i' j' r
  have weight := (gram_weight_at (Γ := Δ) w A' x' k' k' r).eqTrans
    (gram_weight_at w A' x' i' j' r).eqSymm
  have left := (left_column_at (Γ := Δ) A' x' k' k' r).eqTrans selected.eqSymm
  have right := (right_column_at (Γ := Δ) A' x' k' k' r).eqTrans selected.eqSymm
  have natural : Δ ⊢[PRAAx]
      naturalPoint (inst2 (gramWeight w) r (pairT A' (pairT x' (pairT k' k')))) ≐
      naturalPoint (inst2 (gramWeight w) r (pairT A' (pairT x' (pairT i' j')))) := by
    ipra_congr (naturalPoint (var 0) : PTm 1) with [weight] using [subst_naturalPoint]
  exact qmul_congr (qmul_congr natural (point_congr left)) right

/-- Each original weighted Gram diagonal is fixed by Gaussian conjugation. -/
theorem weighted_gram_diagonal_real (w : PTm 2) (A b N x i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] point (cell (weightedGram w A b N x) i i) ≐ cell (weightedGram w A b N x) i i := by
  let z := pairT A (pairT x (pairT i i))
  have h := original_selected_diagonal (Γ := Γ) w A b N x i i false hi
  exact (point_congr h).eqTrans ((dot_diagonal_real (gramWeight w) leftColumn b z).eqTrans h.eqSymm)

/-- Pair the actual original Gram entries with the original columns for one clearing step. -/
def originalResidualData (w : PTm 2) (A b N x i j : PTm n) : PTm n :=
  pairT (cell (weightedGram w A b N x) i i)
    (pairT (qnegative (cell (weightedGram w A b N x) i j)) (pairT A (pairT x (pairT i j))))

private theorem original_residual_data_reads (w : PTm 2) (A b N x i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] originalResidualData w A b N x i j ≐
      residualData (gramWeight w) leftColumn rightColumn b (pairT A (pairT x (pairT i j))) := by
  let z := pairT A (pairT x (pairT i j))
  have d := original_selected_diagonal (Γ := Γ) w A b N x i j false hi
  have a := original_weighted_gram_entry (Γ := Γ) w A b N x hi hj
  have neg : Γ ⊢[PRAAx] qnegative (cell (weightedGram w A b N x) i j) ≐
      qnegative (dot (gramWeight w) leftColumn rightColumn b z) := by
    ipra_congr (qnegative (var 0) : PTm 1) with [a] using [GaussianRationalMetric.subst_qnegative]
  unfold originalResidualData residualData
  ipra_congr (pairT (var 0) (pairT (var 1) (var 2)) : PTm 3) with [d, neg, .eqRefl z]

/-- The residual for column `j` is orthogonal to column `i` of the actual original Gram table. -/
theorem original_weighted_projection_orthogonal (w : PTm 2) (A b N x i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] dot (withParameter (withParameter (gramWeight w)))
      (withParameter (withParameter leftColumn)) (columnCombination rightColumn leftColumn) b
      (originalResidualData w A b N x i j) ≐ qzero := by
  let z := pairT A (pairT x (pairT i j))
  have read := original_residual_data_reads w A b N x i j hi hj
  have changeData : Γ ⊢[PRAAx] dot (withParameter (withParameter (gramWeight w)))
      (withParameter (withParameter leftColumn)) (columnCombination rightColumn leftColumn) b
      (originalResidualData w A b N x i j) ≐
      dot (withParameter (withParameter (gramWeight w))) (withParameter (withParameter leftColumn))
        (columnCombination rightColumn leftColumn) b
        (residualData (gramWeight w) leftColumn rightColumn b z) := by
    ipra_congr (dot (withParameter (withParameter (gramWeight w))) (withParameter (withParameter leftColumn))
      (columnCombination rightColumn leftColumn) (var 0) (var 1) : PTm 2) with [.eqRefl b, read]
      using [subst_dot]
  exact changeData.eqTrans (dot_projection_orthogonal _ _ _ b z)

/-- The original diagonal and mixed Gram entries pay exactly for the norm of the cleared residual. -/
theorem original_weighted_projection_squared_norm (w : PTm 2) (A b N x i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    let G := weightedGram w A b N x
    let d := cell G i i
    let a := cell G i j
    let q := cell G j j
    let r := columnCombination rightColumn leftColumn
    Γ ⊢[PRAAx] qadd
      (dot (withParameter (withParameter (gramWeight w))) r r b (originalResidualData w A b N x i j))
      (qmul (qmul (point a) a) d) ≐ qmul (qmul d d) q := by
  intro G d a q r
  let z := pairT A (pairT x (pairT i j))
  let W := withParameter (withParameter (gramWeight w))
  have hd := original_selected_diagonal (Γ := Γ) w A b N x i j false hi
  have hq := original_selected_diagonal (Γ := Γ) w A b N x i j true hj
  have ha := original_weighted_gram_entry (Γ := Γ) w A b N x hi hj
  have hData := original_residual_data_reads (Γ := Γ) w A b N x i j hi hj
  have nr : Γ ⊢[PRAAx] dot W r r b (originalResidualData w A b N x i j) ≐
      dot W r r b (residualData (gramWeight w) leftColumn rightColumn b z) := by
    ipra_congr (dot W r r (var 0) (var 1) : PTm 2) with [.eqRefl b, hData] using [subst_dot]
  exact (qadd_congr nr (qmul_congr (qmul_congr (point_congr ha) ha) hd)).eqTrans
    ((dot_projection_squared_norm (gramWeight w) leftColumn rightColumn b z).eqTrans
      (qmul_congr (qmul_congr hd hd) hq).eqSymm)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowGramProjection
