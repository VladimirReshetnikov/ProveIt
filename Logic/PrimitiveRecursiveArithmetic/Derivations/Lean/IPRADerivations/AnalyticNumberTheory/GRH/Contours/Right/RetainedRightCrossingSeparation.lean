import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedInteriorCommonMesh
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedVerticalContourClearance
import IPRADerivations.AnalyticNumberTheory.GoldbachEuler.CanonicalDecomposition
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorRightStripSplitMargin
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.RootProducts.GaussianReconstructionRoots

/-! # Separation of crossed retained roots from the verified right strip -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightCrossingSeparation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Probability.Variance (ad)
open LeanProofs.IPRA.Probability.MedianWeighted (ad_mul)
open LeanProofs.IPRA.AnalyticNumberTheory.CanonicalDecomposition (ad_zero)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (le_mul_mono)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.BoundedSyntax (formula)
open GaussianRationalHorner (canonical canonical_pair canonical_unique qmul qzero represents scalar_congr
  zero_represents)
open GaussianRationalL1 (rawDen rawGaussian raw_den_positive raw_represents)
open GaussianRationalLowerBounds (lower_congr lower_to_cleared)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)
open GaussianRationalReconstruction (product)
open QuadraticRightBoxGrid (centeredVertex)
open ComplexLogarithmRemainder (re im normSq_zero zeroCode)
open GeneratedExponentTables (block count)
open NonprincipalExponentTaylorSplit (roots leading status)
open RetainedRectangleRootSelection (crossingBit crossing_bit_iff)
open RetainedInteriorRootSquare (realPositive realNegative imagPositive imagNegative)
open QuarticTaylorCoefficientProgram (anchor)
open RationalIntegerNormalization (normalize normalize_preserves_value)
open RationalNormalForm (normalize_well_formed)
open RetainedHorizontalContourClearance (rootGapDenominator)
open RetainedVerticalContourClearance (realGapNumerator)
open RetainedInteriorCommonMesh (commonDenominator localFactor local_factor_correct)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

private theorem crossing_height (J S L U H r : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hU : Γ ⊢[PRAAx] le U (S*H))
    (hit : Γ ⊢[PRAAx] crossingBit J S L U r ≐ one) :
    Γ ⊢[PRAAx] le (imagNegative r) (rawDen r*H+imagPositive r) ⋏
      le (imagPositive r) (rawDen r*H+imagNegative r) := by
  let d := rawDen r
  let p := imagPositive r
  let b := imagNegative r
  have h := (crossing_bit_iff (Γ := Γ) J S L U r).iffMp hit
  have h' : Γ ⊢[PRAAx] le (S*b) (U*d+S*p) ⋏ le (S*p) (U*d+S*b) := h.andE₂.andE₂
  have bound (a c : PTm n) (h : Γ ⊢[PRAAx] le (S*a) (U*d+S*c)) :
      Γ ⊢[PRAAx] le a (d*H+c) :=
    mul_le_cancel_at (Common.pos_of_one_le hS)
      (le_trans h (le_congr (.eqRefl _) (by ipra_ring)
        (add_le_add_right (S*c) (mul_le_mul_right d hU))))
  exact .andI (bound b p h'.andE₁) (bound p b h'.andE₂)

/-- The exact row at which a root on the right edge would be tested. -/
def rightVertexRow (H r : PTm n) : PTm n :=
  monus (rawDen r*H+imagPositive r) (imagNegative r)

theorem right_vertex_row_le (J S L U H r : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hU : Γ ⊢[PRAAx] le U (S*H))
    (hit : Γ ⊢[PRAAx] crossingBit J S L U r ≐ one) :
    Γ ⊢[PRAAx] le (rightVertexRow H r) (two*(rawDen r*H)) := by
  let d := rawDen r
  let p := imagPositive r
  let b := imagNegative r
  let j := rightVertexRow H r
  have heights := crossing_height J S L U H r hS hU hit
  have ej : Γ ⊢[PRAAx] j+b ≐ d*H+p :=
    (add_comm j b).eqTrans (eq_add_of_le heights.andE₁).eqSymm
  exact le_of_add_le_add_right (c := b) (le_congr ej.eqSymm (by ipra_ring)
    (add_le_add_left (d*H) heights.andE₂))

/-- A lower bound at the exact right-strip vertex excludes the crossed
root, using the same ordered root product that contains it. -/
theorem right_ne_of_root_product_lower (A R J S L U H i : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hU : Γ ⊢[PRAAx] le U (S*H))
    (live : Γ ⊢[PRAAx] lt i (length R))
    (can : Γ ⊢[PRAAx] canonical (entry R i))
    (hit : Γ ⊢[PRAAx] crossingBit J S L U (entry R i) ≐ one)
    (hl : let r := entry R i
      let d := rawDen r
      Γ ⊢[PRAAx] GaussianRationalLowerBounds.lower
        (qmul A (product R (length R) (centeredVertex J d H (two*d) (rightVertexRow H r)))) one (num 8)) :
    Γ ⊢[PRAAx] neg (realPositive J (entry R i) ≐ two*rawDen (entry R i)+realNegative (entry R i)) := by
  let r := entry R i
  let d := rawDen r
  let p := imagPositive r
  let b := imagNegative r
  let j := rightVertexRow H r
  have hd : Γ ⊢[PRAAx] le one d := raw_den_positive r
  have heights := crossing_height J S L U H r hS hU hit
  have ej : Γ ⊢[PRAAx] j+b ≐ d*H+p :=
    (add_comm j b).eqTrans (eq_add_of_le heights.andE₁).eqSymm
  let w := centeredVertex J d H (two*d) j
  let x : ZT n := ⟨two*d,d*anchor J⟩
  let y : ZT n := ⟨j,d*H⟩
  have cw : Γ ⊢[PRAAx] canonical w :=
    canonical_pair _ _ (normalize_well_formed x d hd) (normalize_well_formed y d hd)
  have cy : Γ ⊢[PRAAx] ZT.eq y (im (rawGaussian r)) := by
    have h := natEq ej
    apply ZT.derive
    change 𝔞 j - 𝔞(d*H) = 𝔞 p - 𝔞 b
    ipra_simps
    linear_combination h
  have hy : Γ ⊢[PRAAx] RationalArithmetic.represents (sndT w) (im (rawGaussian r)) d :=
    scalar_congr (snd_pair _ _).eqSymm cy (.eqRefl _) (normalize_preserves_value y d hd)
  refine .impI ?_
  let AtEdge := realPositive J r ≐ two*d+realNegative r
  have atEdge : AtEdge :: Γ ⊢[PRAAx] AtEdge := .hyp0
  have cx : AtEdge :: Γ ⊢[PRAAx] ZT.eq x (re (rawGaussian r)) := by
    have expanded : AtEdge :: Γ ⊢[PRAAx]
        (re (rawGaussian r)).pos+anchor J*d ≐ two*d+(re (rawGaussian r)).neg := atEdge
    have h := natEq expanded
    apply ZT.derive
    dsimp only [x,ZT.toZ]
    ipra_simps
    linear_combination -h
  have hx : AtEdge :: Γ ⊢[PRAAx] RationalArithmetic.represents (fstT w) (re (rawGaussian r)) d :=
    scalar_congr (fst_pair _ _).eqSymm cx (.eqRefl _) (normalize_preserves_value x d hd.wk)
  have v : AtEdge :: Γ ⊢[PRAAx] represents w (rawGaussian r) d := .andI hx hy.wk
  have ew := canonical_unique w r (rawGaussian r) d cw.wk can.wk hd.wk v (raw_represents r)
  have ep : AtEdge :: Γ ⊢[PRAAx] product R (length R) w ≐ product R (length R) r := by
    ipra_congr (product (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl _, .eqRefl _, ew]
  have prod_zero := GaussianReconstructionRoots.product_listed_zero (Γ := AtEdge :: Γ) R (length R) i live.wk
  have ez := (qmul_congr (.eqRefl A) (ep.eqTrans prod_zero)).eqTrans (qmul_zero_right A)
  have low := lower_congr ez (.eqRefl one) (.eqRefl (num 8)) hl.wk
  have eight : AtEdge :: Γ ⊢[PRAAx] le one (num 8) := le_of_eq_add (d := num 7) (by ipra_ring)
  have bad := lower_to_cleared qzero zeroCode one one (num 8) (le_refl _) eight (zero_represents one) low
  exact lt_irrefl zero _ (le_congr (by ipra_ring)
    ((congrMul (.eqRefl _) normSq_zero).eqTrans (mul_zero _)) bad)

/-- A crossed root on the right edge would itself be an original right-strip
vertex, at mesh denominator equal to its raw denominator. -/
theorem crossed_root_right_ne (q ordinal J k S L U H i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hJ : Γ ⊢[PRAAx] le H (J+num 8)) (hk : Γ ⊢[PRAAx] le (num 550) k)
    (hS : Γ ⊢[PRAAx] le one S) (hU : Γ ⊢[PRAAx] le U (S*H))
    (hs : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] status (sndT T) q (fstT T) J k ≐ one) :
    let T := entry (block q) ordinal
    let R := roots (sndT T) q (fstT T) J k
    let r := entry R i
    (Γ ⊢[PRAAx] lt i (length R)) →
    (Γ ⊢[PRAAx] canonical r) →
    (Γ ⊢[PRAAx] crossingBit J S L U r ≐ one) →
    (Γ ⊢[PRAAx] neg (realPositive J r ≐ two*rawDen r+realNegative r)) := by
  intro T R r live can hit
  let d := rawDen r
  have hd : Γ ⊢[PRAAx] le one d := raw_den_positive r
  have hj := right_vertex_row_le J S L U H r hS hU hit
  have lower := RetainedTaylorRightStripSplitMargin.root_product_lower q ordinal J k d H (two*d)
    (rightVertexRow H r) hq ho hd (le_refl _) (le_of_eq_add (d := two*d) (by ipra_ring)) hj hJ hk hs
  exact right_ne_of_root_product_lower (leading (sndT T) q (fstT T) J k) R J S L U H i hS hU live can hit lower

/-- A nonzero right-coordinate gap is at least one raw denominator unit,
independently of the sampling mesh. -/
theorem right_clearance_of_ne (J S E r : PTm n)
    (hE : Γ ⊢[PRAAx] le (rawDen r) E)
    (hne : Γ ⊢[PRAAx] neg (realPositive J r ≐ two*rawDen r+realNegative r)) :
    Γ ⊢[PRAAx] le (one*rootGapDenominator S r) (E*realGapNumerator J (two*S) S r) := by
  let a := two*rawDen r+realNegative r
  let b := realPositive J r
  have hgap : Γ ⊢[PRAAx] le one (ad a b) := by
    refine .orE (zero_or_succ (ad a b)) ?_ (Order.zero_lt_of_eq_succ .hyp0)
    exact .botE _ (.impE hne.wk (ad_zero (.hyp0 : (ad a b ≐ zero) :: Γ ⊢[PRAAx] ad a b ≐ zero)).eqSymm)
  have lhs : Γ ⊢[PRAAx] rawDen r*(S*one) ≐ one*rootGapDenominator S r := by
    dsimp only [rootGapDenominator]
    ipra_ring
  have edge : Γ ⊢[PRAAx] realGapNumerator J (two*S) S r ≐ ad (S*a) (S*b) := by
    change Γ ⊢[PRAAx] ad (rawDen r*(two*S)+S*(re (rawGaussian r)).neg)
      (rawDen r*(S*anchor J)+S*(re (rawGaussian r)).pos) ≐ ad (S*a) (S*b)
    ipra_congr (ad (var 0) (var 1) : PTm 2) with
      [by dsimp only [a,realNegative]; ipra_ring, by dsimp only [b,realPositive]; ipra_ring] using [ad]
  have rhs := congrMul (.eqRefl E) ((edge.eqTrans (ad_mul S a b)).eqSymm)
  exact le_congr lhs rhs (le_mul_mono hE (mul_le_mul_left S hgap))

theorem root_denominator_le_common (R i : PTm n) (live : Γ ⊢[PRAAx] lt i (length R)) :
    Γ ⊢[PRAAx] le (rawDen (entry R i)) (commonDenominator R) := by
  let D := rawDen (entry R i)
  let C := commonDenominator R
  have paid := local_factor_correct one R i (le_refl one) live
  exact le_congr (one_mul D) (paid.andE₂.eqSymm.eqTrans (one_mul C)) (mul_le_mul_right D paid.andE₁)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightCrossingSeparation
