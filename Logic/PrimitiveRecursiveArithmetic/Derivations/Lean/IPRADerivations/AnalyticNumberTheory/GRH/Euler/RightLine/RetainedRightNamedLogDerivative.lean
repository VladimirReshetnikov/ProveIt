import IPRADerivations.AnalyticNumberTheory.GRH.Euler.RightLine.RetainedRightNamedEulerDerivative
import IPRADerivations.Analysis.Names.Arithmetic.GaussianNameReciprocal

/-! The original named right logarithmic derivative cancels the raw Dirichlet factor. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightNamedLogDerivative

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEuclideanDistanceName (pointCN)
open GaussianFastValueCut (distance_difference_same)
open GaussianNameArithmetic (multiplyF multiplyData multiplyModulus multiply_fast multiply_equivalent
  subst_multiplyData subst_multiplyModulus)
open GaussianNameBounds (U sample_bound subst_U)
open GaussianNameEquivalence (crossEquivalent cross_to_diagonal diagonal_refl cross_trans)
open GaussianNameReciprocal (apart)
open GaussianNameRingLaws (equivalent_of_envelope multiply_associative multiply_unit_right multiply_sample_error
  negativeF negativeData negative_fast negative_equivalent negative_sample_error subst_negativeData through_identity)
open GaussianPolynomialCoefficientDifferences (scalar_scaled_difference)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same)
open GaussianRationalHorner (qmul qzero)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_zero_right qsub_congr)
open GaussianValueNormalizerExtensionality (rawDiagonal)
open RetainedRightNamedEulerDerivative (derivative_euler_cross dirichletVertex eulerVertex)
open RetainedRightStridedPrefixDifference (right_vertex_source)
open RetainedRightTaylorDerivativeName (source)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def signProductCost (f g : PR 2) (x y : PTm n) : PTm n :=
  (multiplyModulus (negativeF f) g (negativeData x) y+one+U g y*GaussianNameRingLaws.three)+
    (GaussianNameRingLaws.three+(zero+(multiplyModulus f g x y+one)))

ipra_subst signProductCost [subst_multiplyModulus,subst_negativeData,subst_U,GaussianNameRingLaws.three,one,two]

private theorem sign_product_at (f g : PR 2) (x y k : PTm n)
    (hf : Γ ⊢[PRAAx] pointCN f x) (hg : Γ ⊢[PRAAx] pointCN g y) :
    Γ ⊢[PRAAx] distanceBounded
      (ap2 (multiplyF (negativeF f) g) k (multiplyData (negativeF f) g (negativeData x) y))
      (ap2 (negativeF (multiplyF f g)) k (negativeData (multiplyData f g x y)))
      (signProductCost f g x y) (unit k) := by
  let a := ap2 f k x
  let b := ap2 g k y
  let P := multiplyF f g
  let p := multiplyData f g x y
  let d := ap2 (negativeF f) k (negativeData x)
  let hK := unit_positive (Γ := Γ) k
  have hP := multiply_fast f g x y hf hg
  have hn := negative_fast f x hf
  have l₀ := multiply_sample_error (negativeF f) g (negativeData x) y k hn hg
  have l₁ := distance_mul_left_one hK (sample_bound g y k hg) (negative_sample_error f x k hf)
  have l₂ := distance_congr (qmul_commutative b d) (qmul_commutative b (qsub qzero a)) (.eqRefl _) (.eqRefl _) l₁
  have left := distance_triangle_same _ _ _ _ _ _ hK l₀ l₂
  have r₀ := negative_sample_error P p k hP
  have r₁ := distance_difference_same qzero (ap2 P k p) qzero (qmul a b)
    zero (multiplyModulus f g x y+one) (unit k) hK (distance_refl_zero qzero (unit k) hK)
    (multiply_sample_error f g x y k hf hg)
  have right := distance_triangle_same _ _ _ _ _ _ hK r₀ r₁
  have sign : Γ ⊢[PRAAx] qmul (qsub qzero a) b ≐ qsub qzero (qmul a b) :=
    (qmul_commutative _ _).eqTrans ((scalar_scaled_difference b qzero a).eqSymm.eqTrans
      (qsub_congr (qmul_zero_right b) (qmul_commutative b a)))
  exact through_identity _ _ _ _ _ _ _ hK left right sign

private theorem sign_product (f g : PR 2) (x y : PTm n)
    (hf : Γ ⊢[PRAAx] pointCN f x) (hg : Γ ⊢[PRAAx] pointCN g y) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF (negativeF f) g) (negativeF (multiplyF f g))
      (multiplyData (negativeF f) g (negativeData x) y) (negativeData (multiplyData f g x y)) := by
  refine equivalent_of_envelope _ _ _ _ (signProductCost f g x y)
    (multiply_fast (negativeF f) g _ _ (negative_fast f x hf) hg)
    (negative_fast (multiplyF f g) _ (multiply_fast f g x y hf hg)) (.allI ?_)
  have hf' := GaussianEuclideanDistanceName.shift_pointCN hf
  have hg' := GaussianEuclideanDistanceName.shift_pointCN hg
  simpa only [rawDiagonal,Syn.shift,subst_signProductCost,subst_multiplyData,subst_negativeData] using
    sign_product_at f g (Syn.shift x) (Syn.shift y) (var 0) hf' hg'

private theorem raw_regular (q o J S H j : PTm n) (h : Γ ⊢[PRAAx] source q o J S H j) :
    Γ ⊢[PRAAx] pointCN RawCharacterStridedName.nameF (dirichletVertex q o S H j) :=
  RawCharacterStridedName.name_pointCN q o (two*S) S j (S*H) S H (num 16)
    (right_vertex_source q o S H j h.andE₁.andE₁ h.andE₁.andE₂ h.andE₂.andE₁ (le_of_lt h.andE₂.andE₂.andE₁))

def logarithmicDerivativeF : PR 2 :=
  multiplyF RetainedRightTaylorDerivativeName.nameF (GaussianNameReciprocal.nameF RawCharacterStridedName.nameF)

def logarithmicDerivativeData (q o J S H j h : PTm n) : PTm n :=
  multiplyData RetainedRightTaylorDerivativeName.nameF (GaussianNameReciprocal.nameF RawCharacterStridedName.nameF)
    (RetainedRightTaylorDerivativeName.data q o J S H j)
    (GaussianNameReciprocal.nameData h (dirichletVertex q o S H j))

theorem logarithmic_derivative_regular (q o J S H j h : PTm n)
    (hs : Γ ⊢[PRAAx] source q o J S H j)
    (ha : Γ ⊢[PRAAx] apart RawCharacterStridedName.nameF h (dirichletVertex q o S H j)) :
    Γ ⊢[PRAAx] pointCN logarithmicDerivativeF (logarithmicDerivativeData q o J S H j h) :=
  multiply_fast _ _ _ _ (RetainedRightTaylorDerivativeName.name_pointCN q o J S H j hs)
    (GaussianNameReciprocal.name_fast _ _ _ (raw_regular q o J S H j hs) ha)

private theorem cancel_signed_factor (D E R : PR 2) (d x y h : PTm n)
    (dReg : Γ ⊢[PRAAx] pointCN D d) (eReg : Γ ⊢[PRAAx] pointCN E x)
    (rReg : Γ ⊢[PRAAx] pointCN R y) (apartR : Γ ⊢[PRAAx] apart R h y)
    (he : Γ ⊢[PRAAx] crossEquivalent D (negativeF (multiplyF E R)) d (negativeData (multiplyData E R x y))) :
    let I := GaussianNameReciprocal.nameF R
    Γ ⊢[PRAAx] crossEquivalent (multiplyF D I) (negativeF E)
      (multiplyData D I d (GaussianNameReciprocal.nameData h y)) (negativeData x) := by
  intro I
  let z := GaussianNameReciprocal.nameData h y
  let P := multiplyF E R
  let p := multiplyData E R x y
  let Q := multiplyF P I
  let a := multiplyData P I p z
  let M := multiplyF R I
  let b := multiplyData R I y z
  have iReg : Γ ⊢[PRAAx] pointCN I z := GaussianNameReciprocal.name_fast R h y rReg apartR
  have pReg : Γ ⊢[PRAAx] pointCN P p := multiply_fast E R x y eReg rReg
  have changeNumerator : Γ ⊢[PRAAx] crossEquivalent (multiplyF D I) (multiplyF (negativeF P) I)
      (multiplyData D I d z) (multiplyData (negativeF P) I (negativeData p) z) :=
    multiply_equivalent D (negativeF P) I I d (negativeData p) z z
      dReg (negative_fast P p pReg) iReg iReg
      (cross_to_diagonal D (negativeF P) d (negativeData p) he) (diagonal_refl I z)
  have assoc := multiply_associative E R I x y z eReg rReg iReg
  have inverse := GaussianNameReciprocal.product_one R h y rReg apartR
  have cancel : Γ ⊢[PRAAx] crossEquivalent Q E a x :=
    cross_trans Q (multiplyF E M) E a (multiplyData E M x b) x assoc
      (multiply_unit_right E M x b y eReg (multiply_fast R I y z rReg iReg) inverse)
  have signedCancel := negative_equivalent Q E a x (multiply_fast P I p z pReg iReg)
    eReg (cross_to_diagonal Q E a x cancel)
  exact cross_trans _ _ _ _ _ _ changeNumerator
    (cross_trans _ _ _ _ _ _ (sign_product P I p z pReg iReg) signedCancel)

/-- The quotient of the actual scheduled derivative name and the
original raw Dirichlet name is the negative original Euler name. -/
theorem logarithmic_derivative_euler_cross (q o J S H j h : PTm n)
    (hs : Γ ⊢[PRAAx] source q o J S H j)
    (ha : Γ ⊢[PRAAx] apart RawCharacterStridedName.nameF h (dirichletVertex q o S H j)) :
    Γ ⊢[PRAAx] crossEquivalent logarithmicDerivativeF (negativeF RetainedPrimePowerEulerName.nameF)
      (logarithmicDerivativeData q o J S H j h) (negativeData (eulerVertex q o S H j)) :=
  cancel_signed_factor RetainedRightTaylorDerivativeName.nameF RetainedPrimePowerEulerName.nameF
    RawCharacterStridedName.nameF (RetainedRightTaylorDerivativeName.data q o J S H j)
    (eulerVertex q o S H j) (dirichletVertex q o S H j) h
    (RetainedRightTaylorDerivativeName.name_pointCN q o J S H j hs)
    (RetainedPrimePowerEulerName.name_pointCN q o j (S*H) S
      (.andI hs.andE₁.andE₁ (.andI hs.andE₁.andE₂ hs.andE₂.andE₁)))
    (raw_regular q o J S H j hs) ha (derivative_euler_cross q o J S H j hs)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightNamedLogDerivative
