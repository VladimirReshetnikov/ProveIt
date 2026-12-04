import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterMachinPhaseAlgebra
import IPRADerivations.Analysis.Names.Differences.GaussianNamedDifference
import IPRADerivations.Analysis.Names.Rates.GaussianNamedDiagonalRate
import IPRADerivations.Analysis.RationalArithmetic.Scaling.GaussianRationalNaturalScale

/-!
# The literal full-turn name as a sum of arctangent names

The exact Gaussian rational formula for the original full-turn sample
is carried to the corresponding regular sum and difference name.
-/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 1200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterMachinNameAssembly

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterMachinPhaseAlgebra (quarterExpression twiceImaginary full_turn_name_at)
open CharacterPiObservation (arctanSample)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (addF addData add_fast add_equivalent sum_distance)
open GaussianNameEquivalence (crossEquivalent cross_to_diagonal)
open GaussianNameRingLaws (add_sample_error negativeF negativeData negative_fast negative_equivalent)
open GaussianNamedDiagonalRate (diagonalRate cross_of_diagonal_rate)
open GaussianNamedDifference (difference_distance sample_error)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same)
open GaussianRationalHorner (canonical canonical_congr qadd qmul qmul_canonical)
open GaussianRationalMetric (distanceBounded qsub qsub_canonical)
open GaussianRationalNaturalScale (natScale_add natScale_as_product natScale_congr natScale_one_canonical)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qsub_congr)
open StandardGaussianFiniteFolds (naturalPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def doubleNameF (f : PR 2) : PR 2 := addF f f
def doubleData (x : PTm n) : PTm n := addData x x
def fourNameF (f : PR 2) : PR 2 := doubleNameF (doubleNameF f)
def fourData (x : PTm n) : PTm n := doubleData (doubleData x)
def quarterNameF (f g : PR 2) : PR 2 := GaussianNamedDifference.nameF (fourNameF f) g
def quarterData (x y : PTm n) : PTm n := GaussianNamedDifference.data (fourData x) y
def turnNameF (f g : PR 2) : PR 2 := fourNameF (quarterNameF f g)
def turnData (x y : PTm n) : PTm n := fourData (quarterData x y)

private theorem double_regular (f : PR 2) (x : PTm n) (hf : Γ ⊢[PRAAx] pointCN f x) :
    Γ ⊢[PRAAx] pointCN (doubleNameF f) (doubleData x) := add_fast f f x x hf hf

private theorem four_regular (f : PR 2) (x : PTm n) (hf : Γ ⊢[PRAAx] pointCN f x) :
    Γ ⊢[PRAAx] pointCN (fourNameF f) (fourData x) :=
  double_regular _ _ (double_regular _ _ hf)

private theorem four_point (z : PTm n) (hz : Γ ⊢[PRAAx] canonical z) :
    Γ ⊢[PRAAx] qadd (qadd z z) (qadd z z) ≐ qmul (naturalPoint (num 4)) z := by
  have hOne := (natScale_one_canonical z hz).eqSymm
  have hTwo : Γ ⊢[PRAAx] qadd z z ≐ GaussianRationalNaturalScale.natScale two z :=
    (qadd_congr hOne hOne).eqTrans
    ((natScale_add one one z).eqSymm.eqTrans (natScale_congr (by ipra_ring) (.eqRefl z)))
  refine (qadd_congr hTwo hTwo).eqTrans ((natScale_add two two z).eqSymm.eqTrans ?_)
  refine (natScale_congr (by ipra_ring : Γ ⊢[PRAAx] two+two ≐ num 4) (.eqRefl z)).eqTrans
    ((natScale_as_product (num 4) z).eqTrans ?_)
  apply qmul_congr _ (.eqRefl z)
  apply GaussianRationalHorner.cleared_input_exact _ _ one
    (GaussianRationalHorner.ofGaussian_canonical _ _ (le_refl one)) (le_refl one)
  refine GaussianRationalHorner.represents_congr (.eqRefl _) ?_ (.eqRefl _)
    (GaussianRationalNaturalScale.natural_point_represents (num 4))
  open ComplexLogarithmRemainder GaussianRootAlgebra in
    apply equal_of_values <;>
      simp only [re_scale,im_scale,re_one,im_one,eval_re_code,eval_im_code,ZT.toZ_ofNat] <;> ipra_simps <;> ring

theorem four_error (f : PR 2) (x p : PTm n)
    (hf : Γ ⊢[PRAAx] pointCN f x) (hc : Γ ⊢[PRAAx] canonical (ap2 f p x)) :
    Γ ⊢[PRAAx] distanceBounded (ap2 (fourNameF f) p (fourData x))
      (qmul (naturalPoint (num 4)) (ap2 f p x)) (num 9) (unit p) := by
  have hs := double_regular f x hf
  have first := add_sample_error (doubleNameF f) (doubleNameF f) (doubleData x) (doubleData x) p hs hs
  have second := add_sample_error f f x x p hf hf
  have paired := sum_distance _ _ _ _ _ _ _ (unit_positive p) second second
  exact distance_congr (.eqRefl _) (four_point _ hc) (by unfold GaussianNameRingLaws.three; ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ (unit_positive p) first paired)

private theorem quarter_regular (f g : PR 2) (x y : PTm n)
    (hf : Γ ⊢[PRAAx] pointCN f x) (hg : Γ ⊢[PRAAx] pointCN g y) :
    Γ ⊢[PRAAx] pointCN (quarterNameF f g) (quarterData x y) :=
  GaussianNamedDifference.name_regular _ _ _ _ (four_regular f x hf) hg

private theorem quarter_error (f g : PR 2) (x y p : PTm n)
    (hf : Γ ⊢[PRAAx] pointCN f x) (hg : Γ ⊢[PRAAx] pointCN g y)
    (hc : Γ ⊢[PRAAx] canonical (ap2 f p x)) :
    Γ ⊢[PRAAx] distanceBounded (ap2 (quarterNameF f g) p (quarterData x y))
      (qsub (qmul (naturalPoint (num 4)) (ap2 f p x)) (ap2 g p y)) (num 15) (unit p) := by
  have hp := unit_positive (Γ := Γ) p
  have h₁ := sample_error (fourNameF f) g (fourData x) y p (four_regular f x hf) hg
  have h₂ := difference_distance _ _ _ _ _ _ _ hp (four_error f x p hf hc)
    (distance_refl_zero (ap2 g p y) (unit p) hp)
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hp h₁ h₂)

private theorem quarter_canonical (f g : PR 2) (x y p : PTm n) :
    Γ ⊢[PRAAx] canonical (ap2 (quarterNameF f g) p (quarterData x y)) :=
  canonical_congr (GaussianNameArithmetic.add_at (fourNameF f) (GaussianNameRingLaws.negativeF g)
    (fourData x) (GaussianNameRingLaws.negativeData y) p)
    (GaussianFastValueCut.recode_canonical _)

/-- A pointwise match with one of the actual twice-imaginary arctangent prefixes. -/
def matchesBranch (f : PR 2) (x b : PTm n) : Fm PTm n := .all
  (ap2 f (var 0) (Syn.shift x) ≐
    qmul twiceImaginary (arctanSample (Syn.shift b) ((var 0+num 3)+num 5)))

/-- Actual finite prefix readback is sufficient to compare the full-turn sampler
to the regular sum-and-difference name built from the two branches. -/
theorem full_turn_cross_of_branch_matches (f g : PR 2) (x y z : PTm n)
    (hf : Γ ⊢[PRAAx] pointCN f x) (hg : Γ ⊢[PRAAx] pointCN g y)
    (h5 : Γ ⊢[PRAAx] matchesBranch f x (num 5))
    (h239 : Γ ⊢[PRAAx] matchesBranch g y (num 239)) : Γ ⊢[PRAAx]
    crossEquivalent CharacterMachinFullTurnName.fullTurnName (turnNameF f g) z (turnData x y) := by
  apply cross_of_diagonal_rate _ _ _ _ (num 69) (CharacterMachinFullTurnName.name_regular z)
    (four_regular _ _ (quarter_regular f g x y hf hg))
  refine .allI ?_
  let Δ := Γ.map Fm.shift
  let a := Syn.shift x
  let b := Syn.shift y
  let t := Syn.shift z
  let p : PTm (n+1) := var 0
  have haf : Δ ⊢[PRAAx] pointCN f a := by simpa [Fm.shift,Syn.shift,Δ,a] using hf.shift
  have hbg : Δ ⊢[PRAAx] pointCN g b := by simpa [Fm.shift,Syn.shift,Δ,b] using hg.shift
  have ha : Δ ⊢[PRAAx] ap2 f p a ≐ qmul twiceImaginary (arctanSample (num 5) ((p+num 3)+num 5)) := by
    simpa only [matchesBranch,Syn.shift,LeanProofs.IPRA.PTm.subst_num,Δ,a,p] using h5.allOpen
  have hb : Δ ⊢[PRAAx] ap2 g p b ≐ qmul twiceImaginary (arctanSample (num 239) ((p+num 3)+num 5)) := by
    simpa only [matchesBranch,Syn.shift,LeanProofs.IPRA.PTm.subst_num,Δ,b,p] using h239.allOpen
  let W := quarterNameF f g
  let d := quarterData a b
  let h := qsub (qmul (naturalPoint (num 4)) (ap2 f p a)) (ap2 g p b)
  let m := ap2 W p d
  have hp := unit_positive (Γ := Δ) p
  have raw : Δ ⊢[PRAAx] distanceBounded m h (num 15) (unit p) :=
    quarter_error f g a b p haf hbg (canonical_congr ha (qmul_canonical _ _))
  have twoRaw := sum_distance _ _ _ _ _ _ _ hp raw raw
  have fourRaw := sum_distance _ _ _ _ _ _ _ hp twoRaw twoRaw
  have scaled := distance_congr (four_point m (quarter_canonical f g a b p))
    (four_point h (qsub_canonical _ _)) (.eqRefl _) (.eqRefl _) fourRaw
  have full := four_error W d p (quarter_regular f g a b haf hbg) (quarter_canonical f g a b p)
  have err := distance_triangle_same _ _ _ _ _ _ hp full scaled
  have eqAt : Δ ⊢[PRAAx] ap2 CharacterMachinFullTurnName.fullTurnName p t ≐ qmul (naturalPoint (num 4)) h :=
    (full_turn_name_at p t).eqTrans
      (qmul_congr (.eqRefl _) (qsub_congr (qmul_congr (.eqRefl _) ha.eqSymm) hb.eqSymm))
  have result := distance_symmetric _ _ _ _ hp
    (distance_congr (.eqRefl _) eqAt.eqSymm (by ipra_ring : Δ ⊢[PRAAx] num 9+((num 15+num 15)+(num 15+num 15)) ≐ num 69)
      (.eqRefl _) err)
  simpa only [diagonalRate, turnNameF, turnData, fourData, doubleData, quarterData,
    GaussianNameArithmetic.subst_addData, GaussianNamedDifference.subst_data,
    Syn.shift, LeanProofs.IPRA.PTm.subst_num, a,b,t,p,Δ,W,d] using result

private theorem double_congr (f g : PR 2) (x y : PTm n)
    (hf : Γ ⊢[PRAAx] pointCN f x) (hg : Γ ⊢[PRAAx] pointCN g y)
    (he : Γ ⊢[PRAAx] crossEquivalent f g x y) :
    Γ ⊢[PRAAx] crossEquivalent (doubleNameF f) (doubleNameF g) (doubleData x) (doubleData y) := by
  have d := cross_to_diagonal _ _ _ _ he
  exact add_equivalent f g f g x y x y hf hg hf hg d d

private theorem four_congr (f g : PR 2) (x y : PTm n)
    (hf : Γ ⊢[PRAAx] pointCN f x) (hg : Γ ⊢[PRAAx] pointCN g y)
    (he : Γ ⊢[PRAAx] crossEquivalent f g x y) :
    Γ ⊢[PRAAx] crossEquivalent (fourNameF f) (fourNameF g) (fourData x) (fourData y) :=
  double_congr _ _ _ _ (double_regular f x hf) (double_regular g y hg) (double_congr f g x y hf hg he)

/-- Transport the signed fourfold composition through independently checked branch equivalences. -/
theorem turn_congr (f f' g g' : PR 2) (x x' y y' : PTm n)
    (hf : Γ ⊢[PRAAx] pointCN f x) (hfp : Γ ⊢[PRAAx] pointCN f' x')
    (hg : Γ ⊢[PRAAx] pointCN g y) (hgp : Γ ⊢[PRAAx] pointCN g' y')
    (hx : Γ ⊢[PRAAx] crossEquivalent f f' x x') (hy : Γ ⊢[PRAAx] crossEquivalent g g' y y') :
    Γ ⊢[PRAAx] crossEquivalent (turnNameF f g) (turnNameF f' g') (turnData x y) (turnData x' y') := by
  have hfour := four_congr f f' x x' hf hfp hx
  have hneg := negative_equivalent g g' y y' hg hgp (cross_to_diagonal _ _ _ _ hy)
  have hquarter := add_equivalent (fourNameF f) (fourNameF f') (negativeF g) (negativeF g')
    (fourData x) (fourData x') (negativeData y) (negativeData y')
    (four_regular f x hf) (four_regular f' x' hfp) (negative_fast g y hg) (negative_fast g' y' hgp)
    (cross_to_diagonal _ _ _ _ hfour) (cross_to_diagonal _ _ _ _ hneg)
  exact four_congr (quarterNameF f g) (quarterNameF f' g') (quarterData x y) (quarterData x' y')
    (quarter_regular f g x y hf hg) (quarter_regular f' g' x' y' hfp hgp) hquarter

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterMachinNameAssembly
