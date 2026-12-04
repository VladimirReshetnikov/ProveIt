import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterWeightedPhaseAgreement
import IPRADerivations.Analysis.Logarithm.PositiveAxis.GaussianPositiveRationalLogarithmProperness
import IPRADerivations.Analysis.Euler.HarmonicLogarithms.QuadraticBounds.GaussianHarmonicIntervalLinearRemainder
import IPRADerivations.Analysis.Gamma.EulerProducts.Exponents.GaussianMeshLogSign
import IPRADerivations.Analysis.Gamma.EulerProducts.Exponents.Folded.GaussianGammaFoldedApproximantBalance
import IPRADerivations.Analysis.Names.FiniteOperations.Products.Bounds.GaussianBoundedConstantProductName

/-! The actual logarithm of the adjacent positive ratio restores the
older Dirichlet weight, with a second-order logarithmic remainder. -/

set_option autoImplicit false
set_option maxHeartbeats 90000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalWeightRatioName

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianNameArithmetic (addF addData add_fast multiplyF multiplyData multiply_fast)
open GaussianNameEquivalence (crossEquivalent cross_refl cross_symm cross_trans cross_to_diagonal)
open GaussianNameRingLaws (negativeF negativeData negative_fast add_negative add_associative add_commutative
  zeroF zero_fast zero_name_cross multiply_commutative distributive)
open GaussianGammaCanonicalExponent (constantF constant_regular)
open GaussianGammaEulerShift (negativeLogData negative_log_regular)
open GaussianGammaFiniteApproximantName (logExponentF log_regular exponential_input exponentialInputData)
open GaussianPositiveRationalLogarithm (baseF sample fraction)
open GaussianPositiveRationalLogarithmProperness (sample_interval_error)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianReconstructionRoots (distance_triangle)
open RawCharacterNamedAnchorExponential (exponentF exponentData exponent_regular)
open GaussianEuclideanDistanceName (pointCN)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "ratioLogF" => GaussianPositiveRationalLogarithm.logF
local notation "ratioLogData" => GaussianPositiveRationalLogarithm.data

theorem adjacent_log_remainder (H p : PTm n) (hH : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] distanceBounded (sample p (succ H) H) (fraction one H)
      (num 8*(H*H)+unit p) (unit p*(H*H)) := by
  let Q := GammaEulerConstantName.mesh p
  have e : Γ ⊢[PRAAx] RationalGaussianEmbedding.embed (RationalHarmonicInterval.interval (H+one) H Q) ≐
      RationalGaussianEmbedding.embed (RationalHarmonicInterval.interval (succ H) H Q) := by
    ipra_congr (RationalGaussianEmbedding.embed (RationalHarmonicInterval.interval (var 0) (var 1) (var 2)) : PTm 3)
      with [(succ_eq_add_one H).eqSymm, .eqRefl H, .eqRefl Q]
  have hHH := positive_product _ _ hH hH
  have finite := GaussianHarmonicIntervalLinearRemainder.interval_remainder H one Q hH
    (GammaEulerConstantName.mesh_positive p)
  have last := distance_symmetric _ _ _ _ hHH finite
  have joined := distance_triangle _ _ _ (num 8) (unit p) (one*one) (H*H) (unit_positive p) hHH
    (sample_interval_error p (succ H) H (.andI (le_trans hH (le_succ_self _)) hH))
    (distance_congr e (.eqRefl _) (.eqRefl _) (.eqRefl _) last)
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _) joined

theorem paid_adjacent_log_remainder (H p : PTm n) (hH : Γ ⊢[PRAAx] le one H)
    (hp : Γ ⊢[PRAAx] le (H*H) (unit p)) :
    Γ ⊢[PRAAx] distanceBounded (sample p (succ H) H) (fraction one H) (num 9) (H*H) := by
  have hHH := positive_product _ _ hH hH
  refine distance_radius_mono _ _ _ _ _ _ (positive_product _ _ (unit_positive p) hHH) hHH ?_
    (adjacent_log_remainder H p hH)
  let s := fun u => Groth.ι (IPRA.Q.mk Γ u)
  ipra_le s (H*H)*8*sl hp using
    dsimp only [s]
    ipra_simps
    ring

private theorem add_cross (f g h k : PR 2) (x y u v : PTm n)
    (hf : Γ ⊢[PRAAx] pointCN f x) (hg : Γ ⊢[PRAAx] pointCN g y)
    (hh : Γ ⊢[PRAAx] pointCN h u) (hk : Γ ⊢[PRAAx] pointCN k v)
    (ha : Γ ⊢[PRAAx] crossEquivalent f g x y) (hb : Γ ⊢[PRAAx] crossEquivalent h k u v) :
    Γ ⊢[PRAAx] crossEquivalent (addF f h) (addF g k) (addData x u) (addData y v) :=
  GaussianNameArithmetic.add_equivalent f g h k x y u v hf hg hh hk
    (cross_to_diagonal _ _ _ _ ha) (cross_to_diagonal _ _ _ _ hb)

private theorem logarithm_restore (H : PTm n) (hH : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] crossEquivalent (addF ratioLogF logExponentF) logExponentF
      (addData (ratioLogData (succ H) H) (negativeLogData (succ H))) (negativeLogData H) := by
  let N := succ H
  let F := baseF
  let G := logExponentF
  let X := negativeLogData H
  let Y := negativeLogData N
  have hN := le_trans hH (le_succ_self H)
  have hF := log_regular N hN
  have hX := negative_log_regular H hH
  have hY := negative_log_regular N hN
  have move := add_associative F G G N X Y hF hX hY
  have swap := add_cross F F (addF G G) (addF G G) N N (addData X Y) (addData Y X)
    hF hF (add_fast G G X Y hX hY) (add_fast G G Y X hY hX)
    (cross_refl F N hF) (add_commutative G G X Y hX hY)
  have pair := add_cross F F G (negativeF F) N N Y (negativeData N) hF hF hY
    (negative_fast F N hF) (cross_refl F N hF) (GaussianMeshLogSign.original_log_negation N hN)
  have cancel := cross_trans _ _ _ _ _ _ pair (add_negative F N hF)
  have remove := add_cross (addF F G) zeroF G G (addData N Y) X X X
    (add_fast F G N Y hF hY) (zero_fast X) hX hX
    (cross_trans _ _ _ _ _ _ cancel (zero_name_cross N X)) (cross_refl G X hX)
  exact cross_trans _ _ _ _ _ _ move (cross_trans _ _ _ _ _ _ swap
    (cross_trans _ _ _ _ _ _ (cross_symm _ _ _ _ (add_associative F G G N Y X hF hY hX))
      (cross_trans _ _ _ _ _ _ remove (GaussianNameRingLaws.add_zero_left G X hX))))

def amplification (H B : PTm n) : PTm n := H*H+B
def ratioExponentF : PR 2 := GaussianBoundedConstantProductName.nameF ratioLogF
def ratioExponentData (H s B : PTm n) : PTm n :=
  GaussianBoundedConstantProductName.data (amplification H B) s (ratioLogData (succ H) H)

private theorem ratio_input (H s B : PTm n) (hH : Γ ⊢[PRAAx] le one H)
    (hs : Γ ⊢[PRAAx] bounded s B one) :
    Γ ⊢[PRAAx] GaussianBoundedConstantProductName.input ratioLogF (amplification H B) s (ratioLogData (succ H) H) :=
  .andI (GaussianPositiveRationalLogarithm.name_regular (succ H) H (.andI (le_trans hH (le_succ_self H)) hH))
    (GaussianCoefficientNameBounds.bounded_radius_mono_one (le_add_left _ _) hs)

theorem ratio_exponent_regular (H s B : PTm n) (hH : Γ ⊢[PRAAx] le one H)
    (hs : Γ ⊢[PRAAx] bounded s B one) :
    Γ ⊢[PRAAx] pointCN ratioExponentF (ratioExponentData H s B) :=
  GaussianBoundedConstantProductName.name_regular _ _ _ _ (ratio_input H s B hH hs)

theorem exponent_restore (H s B : PTm n) (hH : Γ ⊢[PRAAx] le one H) (hs : Γ ⊢[PRAAx] bounded s B one) :
    Γ ⊢[PRAAx] crossEquivalent (addF ratioExponentF exponentF) exponentF
      (addData (ratioExponentData H s B) (exponentData (succ H) s)) (exponentData H s) := by
  let N := succ H
  let D := ratioLogData N H
  let X := negativeLogData H
  let Y := negativeLogData N
  let F := logExponentF
  let C := constantF
  have hc := constant_regular (Γ := Γ) s
  have hy := negative_log_regular N (le_trans hH (le_succ_self H))
  have hx := negative_log_regular H hH
  have hi := ratio_input H s B hH hs
  have hr := hi.andE₁
  have hz := ratio_exponent_regular H s B hH hs
  have hE := exponent_regular N s (le_trans hH (le_succ_self H))
  have plain := GaussianBoundedConstantProductName.ordinary_product_identity ratioLogF (amplification H B) s D hi
  have replace := add_cross ratioExponentF (multiplyF C ratioLogF) exponentF (multiplyF C F)
    (ratioExponentData H s B) (multiplyData C ratioLogF s D) (exponentData N s) (multiplyData C F s Y)
    hz (multiply_fast C ratioLogF s D hc hr) hE (multiply_fast C F s Y hc hy)
    plain (multiply_commutative F C Y s hy hc)
  have dist := distributive C ratioLogF F s D Y hc hr hy
  have core := GaussianGammaAdjacentCutoff.multiply_cross C C (addF ratioLogF F) F s s (addData D Y) X
    hc hc (add_fast _ _ _ _ hr hy) hx (cross_refl C s hc) (logarithm_restore H hH)
  exact cross_trans _ _ _ _ _ _ replace (cross_trans _ _ _ _ _ _ (cross_symm _ _ _ _ dist)
    (cross_trans _ _ _ _ _ _ core (multiply_commutative C F s X hc hx)))

def ratioF : PR 2 := GaussianRadiusExponentialName.nameF ratioExponentF
def ratioData (H s B : PTm n) : PTm n :=
  exponentialInputData ratioExponentF (ratioExponentData H s B)

theorem weight_name_restore (H s B : PTm n) (hH : Γ ⊢[PRAAx] le one H) (hs : Γ ⊢[PRAAx] bounded s B one) :
    let F := RawCharacterNamedAnchorExponential.nameF
    let D := RawCharacterNamedAnchorExponential.data
    Γ ⊢[PRAAx] crossEquivalent (multiplyF ratioF F) F
      (multiplyData ratioF F (ratioData H s B) (D (succ H) s)) (D H s) :=
  GaussianGammaFoldedApproximantBalance.exponential_product_equivalent ratioExponentF exponentF exponentF
    _ _ _ _ _ _
    (exponential_input _ _ (ratio_exponent_regular H s B hH hs))
    (exponential_input _ _ (exponent_regular (succ H) s (le_trans hH (le_succ_self H))))
    (exponential_input _ _ (exponent_regular H s hH)) (exponent_restore H s B hH hs)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalWeightRatioName
