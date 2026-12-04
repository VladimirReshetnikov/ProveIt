import IPRADerivations.Analysis.Euler.HarmonicLogarithms.Algebra.GaussianHarmonicLogarithmPower
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.GaussianPositiveRationalLogarithmOrder
import IPRADerivations.Analysis.Optimization.Convexity.Moduli.RationalConvexEndpointBudget
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalGaussianRealPart
import IPRADerivations.Analysis.Stirling.Expansions.OddSeries.GaussianStirlingOddCoefficients

/-! # Finite comparison of the original logarithm with dyadic powers -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskDyadicLog

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (fraction fraction_represents)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianPositiveRationalLogarithm (source logF data sample)
open GaussianHarmonicLogarithmName (clock)
open RationalHarmonicInterval (interval horizon numerator common common_value common_canonical at_common)
open RationalArithmetic (add multiply negative)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalValueBounds (radius radius_congr upper_of_radius upper_two_errors_same)
open RationalConvexEndpointBudget (order_of_upper)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_triangle_same distance_congr distance_radius_mono distance_symmetric)
open GaussianRationalNaturalScale (natScale naturalPoint)
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S)
open Products (fact)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

def logTwo (p : PTm n) : PTm n := interval two one (GammaEulerConstantName.mesh (clock p))

def scaled (m x : PTm n) : PTm n := multiply (fraction m one) x

ipra_subst logTwo [RationalHarmonicInterval.subst_interval, GaussianHarmonicLogarithmName.subst_clock,
  GammaEulerConstantName.mesh, GammaEulerConstantName.unit]
ipra_subst scaled

private theorem harmonic_coordinate (p a b : PTm n) : Γ ⊢[PRAAx]
    fstT (GaussianHarmonicLogarithmName.sample p a b) ≐ interval a b (GammaEulerConstantName.mesh (clock p)) := by
  let Q := GammaEulerConstantName.mesh (clock p)
  let L := horizon a b Q
  exact (congrFst (GaussianHarmonicLogarithmName.sample_at p a b)).eqTrans
    ((fst_pair _ _).eqTrans (RationalNormalForm.normalize_fixed_point _ (common_canonical a b Q L)))

private theorem interval_inverse (a b Q : PTm n) :
    Γ ⊢[PRAAx] interval b a Q ≐ negative (interval a b Q) := by
  let L := horizon a b Q
  have h : Γ ⊢[PRAAx] le (horizon b a Q) L :=
    le_congr (congrMul (.eqRefl Q) (add_comm a b)) (.eqRefl _) (le_refl L)
  have p := GammaEulerMesh.factorial_positive (Γ := Γ) L
  have e : Γ ⊢[PRAAx] common b a Q L ≐ negative (interval a b Q) := by
    apply RationalFiniteSum.canonical_equal _ _ _ _ _ _
      (common_canonical b a Q L) (RationalArithmetic.negative_guard _)
      (common_value b a Q L)
      (RationalRepresentations.represents_negative _ _ _ (common_value a b Q L)) p p
    apply ZT.derive
    simp only [ZT.toZ_mul, ZT.toZ_neg, ZT.toZ_ofNat]
    simp only [numerator, ZT.toZ]
    ring
  exact (at_common b a Q L h).eqSymm.eqTrans e

theorem logTwo_lower (p : PTm n) :
    Γ ⊢[PRAAx] rationalLE (fraction one two) (logTwo p) := by
  let Q := GammaEulerConstantName.mesh (clock p)
  let L := horizon two one Q
  let F := fact L
  let U := Q*two
  let V := Q*one
  have hQ := GammaEulerConstantName.mesh_positive (Γ := Γ) (clock p)
  have hV : Γ ⊢[PRAAx] le one V := positive_product _ _ hQ (le_refl one)
  have step : Γ ⊢[PRAAx] V+Q ≐ U := by dsimp only [U,V]; ipra_ring
  have hU : Γ ⊢[PRAAx] le one U := le_trans hV (le_congr (.eqRefl _) step (le_add_right V Q))
  have quot := GammaEulerMesh.factorial_quotient U L hU (RationalHarmonicInterval.left_horizon two one Q)
  have div : Γ ⊢[PRAAx] F ≐ (V+Q)*quo F U :=
    quot.eqSymm.eqTrans (congrMul step.eqSymm (.eqRefl _))
  have h := LeanProofs.IPRA.AnalyticNumberTheory.LogElementary.log_lower V Q div
  have read := congrAp2 (sumF LeanProofs.IPRA.AnalyticNumberTheory.Harmonic.hB) step (.eqRefl F)
  have hh : Γ ⊢[PRAAx] le (Q*(two*S V F+F)) (Q*(two*S U F)) :=
    le_congr (by dsimp only [V]; ipra_ring) ((congrMul step read).eqTrans (by dsimp only [U]; ipra_ring)) h
  have low := RationalValueBounds.positive_cancel hQ hh
  apply RationalArithmetic.order_of_representations _ _ _ _ two F
    (fraction_represents one two (Common.one_le_succ one)) (common_value two one Q L)
    (Common.one_le_succ one) (GammaEulerMesh.factorial_positive L)
  apply zle_of_toZ (monus (two*S U F) (two*S V F+F))
  have e := natEq (eq_add_of_le low)
  simp only [ZT.toZ_mul, ZT.toZ_ofNat]
  simp only [numerator, ZT.toZ]
  dsimp only [U,V,F] at e ⊢
  ipra_simps
  linear_combination -e

theorem logTwo_upper (p : PTm n) :
    Γ ⊢[PRAAx] rationalLE (logTwo p) (fraction one one) := by
  let Q := GammaEulerConstantName.mesh (clock p)
  let L := horizon two one Q
  let F := fact L
  let U := Q*two
  let V := Q*one
  have hQ := GammaEulerConstantName.mesh_positive (Γ := Γ) (clock p)
  have step : Γ ⊢[PRAAx] V+Q ≐ U := by dsimp only [U,V]; ipra_ring
  have hVU : Γ ⊢[PRAAx] le V U := le_congr (.eqRefl _) step (le_add_right V Q)
  have gap : Γ ⊢[PRAAx] monus U V ≐ Q :=
    (congrMonus step.eqSymm (.eqRefl V)).eqTrans (add_monus' Q V)
  have h := RationalHarmonicIntervalVariation.harmonic_increment U V F hVU
  have hs : Γ ⊢[PRAAx] le (Q*S U F) (Q*(S V F+F)) :=
    le_congr (congrMul (Common.mul_one_right Q) (.eqRefl _))
      ((congrAdd (congrMul (Common.mul_one_right Q) (.eqRefl _)) (congrMul gap (.eqRefl _))).eqTrans (by ipra_ring)) h
  have upper := RationalValueBounds.positive_cancel hQ hs
  apply RationalArithmetic.order_of_representations _ _ _ _ F one
    (common_value two one Q L) (fraction_represents one one (le_refl one))
    (GammaEulerMesh.factorial_positive L) (le_refl one)
  apply zle_of_toZ (monus (S V F+F) (S U F))
  have e := natEq (eq_add_of_le upper)
  simp only [ZT.toZ_mul, ZT.toZ_ofNat]
  simp only [numerator, ZT.toZ]
  dsimp only [U,V,F] at e ⊢
  ipra_simps
  linear_combination -e

theorem logTwo_sign (p : PTm n) : Γ ⊢[PRAAx] GaussianPositiveRealArithmetic.sign (logTwo p) := by
  let Q := GammaEulerConstantName.mesh (clock p)
  let L := horizon two one Q
  let F := fact L
  let U := Q*two
  let V := Q*one
  let n := monus (S U F) (S V F)
  have hUV : Γ ⊢[PRAAx] le V U :=
    le_congr (.eqRefl _) (show Γ ⊢[PRAAx] V+Q ≐ U by dsimp only [U,V]; ipra_ring) (le_add_right V Q)
  have e := natEq (eq_add_of_le (LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev.S_mono F hUV))
  have hn : Γ ⊢[PRAAx] ZT.eq (numerator two one Q L) (ZT.ofNat n) := by
    apply ZT.derive
    simp only [ZT.toZ_ofNat]
    simp only [numerator, ZT.toZ]
    dsimp only [n,U,V,F] at e ⊢
    ipra_simps
    linear_combination e
  exact GaussianRationalL1.nonnegative_of_representation _ _ _ (GammaEulerMesh.factorial_positive L)
    (GaussianRationalHorner.scalar_congr (.eqRefl _) hn (.eqRefl _) (common_value two one Q L))

private theorem real_scale (m q : PTm n) :
    Γ ⊢[PRAAx] fstT (natScale m q) ≐ scaled m (fstT q) := by
  have scalar : Γ ⊢[PRAAx] naturalPoint m ≐ RationalGaussianEmbedding.embed (fraction m one) :=
    (GaussianStirlingOddCoefficients.fraction_embed m one (le_refl _)).eqSymm
  have e := (GaussianRationalNaturalScale.natScale_as_product (Γ := Γ) m q).eqTrans
    ((GaussianRationalPowerAlgebra.qmul_commutative _ _).eqTrans
      (GaussianRationalSyntheticDivision.qmul_congr (.eqRefl _) scalar))
  exact (congrFst e).eqTrans ((RationalGaussianRealPart.real_product q (fraction m one)).eqTrans
    (RationalAlgebra.multiply_commutative _ _))

/-- The actual rational logarithm, at the same clock, has a finite upper
order with just its two observation errors. -/
theorem sample_order (p a b c d : PTm n)
    (ha : Γ ⊢[PRAAx] source a b) (hc : Γ ⊢[PRAAx] source c d)
    (h : Γ ⊢[PRAAx] le (a*d) (b*c)) :
    Γ ⊢[PRAAx] rationalLE (fstT (sample p a b)) (add (fstT (sample p c d)) (fraction two (unit p))) := by
  have order := GaussianPositiveRationalLogarithmOrder.logarithm_order a b c d ha hc h
  have finite := GaussianNamedPositiveExponentialOrder.real_order_at logF logF (data a b) (data c d) p p order
  exact order_of_upper _ _ _ _ (unit_positive p) (upper_two_errors_same (unit_positive p) finite)

/-- The original logarithm of a rational power and the scaled finite
harmonic observation share an explicit same-clock metric bound. -/
theorem power_comparison (p a b m : PTm n) (hs : Γ ⊢[PRAAx] source a b) :
    Γ ⊢[PRAAx] distanceBounded (sample p (pw a m) (pw b m))
      (natScale m (GaussianHarmonicLogarithmName.sample p a b)) (two+two*m) (unit p) := by
  have power := GaussianHarmonicLogarithmPower.power_source a b m hs
  have h₁ := GaussianHarmonicLogarithmName.independent_original p p (pw a m) (pw b m) power
  have hp := unit_positive (Γ := Γ) p
  have h₂ := distance_radius_mono _ _ _ _ two (unit p) (positive_product _ _ hp hp) hp
    (le_of_eq_add (d := zero) (by ipra_ring)) h₁
  exact distance_triangle_same _ _ _ _ _ _ hp h₂ (GaussianHarmonicLogarithmPower.finite_sample_error p a b m hs)

theorem power_order (p a b m : PTm n) (hs : Γ ⊢[PRAAx] source a b) :
    Γ ⊢[PRAAx] rationalLE (fstT (sample p (pw a m) (pw b m)))
      (add (scaled m (interval a b (GammaEulerConstantName.mesh (clock p)))) (fraction (two+two*m) (unit p))) := by
  have hp := unit_positive (Γ := Γ) p
  have r := GaussianNamedPositiveExponentialOrder.scalar_coordinate_distance _ _ _ _ hp (power_comparison p a b m hs)
  have e := (real_scale (Γ := Γ) m (GaussianHarmonicLogarithmName.sample p a b)).eqTrans
    (RationalAlgebra.multiply_congr (.eqRefl _) (harmonic_coordinate p a b))
  exact order_of_upper _ _ _ _ hp (upper_of_radius _ _ _ _ (radius_congr (.eqRefl _) e (.eqRefl _) (.eqRefl _) r))

theorem same_fraction_add (a b d : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] add (fraction a d) (fraction b d) ≐ fraction (a+b) d := by
  have lhs := RationalRepresentations.represents_add (Γ := Γ) _ _ _ _ _ _
    (fraction_represents a d hd) (fraction_represents b d hd)
  have rhs := fraction_represents (Γ := Γ) (a+b) d hd
  apply RationalFiniteSum.canonical_equal _ _ _ _ _ _ (RationalArithmetic.add_guard _ _)
    (RationalNormalForm.normalize_well_formed _ _ hd) lhs rhs (positive_product _ _ hd hd) hd
  apply ZT.derive
  simp only [ZT.toZ_mul, ZT.toZ_add, ZT.toZ_ofNat]
  ipra_simps
  ring

theorem dyadic_upper (p a b m : PTm n) (hs : Γ ⊢[PRAAx] source a b)
    (h : Γ ⊢[PRAAx] le a (b*pw two m)) :
    Γ ⊢[PRAAx] rationalLE (fstT (sample p a b))
      (add (scaled m (logTwo p)) (fraction (num 4+two*m) (unit p))) := by
  have source' := GaussianHarmonicLogarithmPower.power_source (Γ := Γ) two one m
    (.andI (Common.one_le_succ one) (le_refl one))
  have order : Γ ⊢[PRAAx] le (a*pw one m) (b*pw two m) :=
    le_congr ((congrMul (.eqRefl _) (pw_base_one m)).eqTrans (Common.mul_one_right _)).eqSymm (.eqRefl _) h
  have first := sample_order p a b _ _ hs source' order
  have second := power_order (Γ := Γ) p two one m (.andI (Common.one_le_succ one) (le_refl one))
  have hp := unit_positive (Γ := Γ) p
  have err : Γ ⊢[PRAAx] add (fraction (two+two*m) (unit p)) (fraction two (unit p)) ≐
      fraction (num 4+two*m) (unit p) :=
    (same_fraction_add _ _ _ hp).eqTrans
      (by ipra_congr (fraction (var 0) (var 1) : PTm 2) with [by ipra_ring, Prf.eqRefl (unit p)])
  have rhs := (RationalAlgebra.add_associative (scaled m (logTwo p)) _ _).eqTrans
    (RationalAlgebra.add_congr (.eqRefl _) err)
  exact RationalArgmin.transitive first (rationalLE_congr (.eqRefl _) rhs
    (GaussianRationalSyntheticBounds.add_monotone _ _ _ _ second (RationalArgmin.reflexive _)))

/-- The same-clock harmonic cost of an exact dyadic power below the
source argument is paid by the actual logarithm sample of that argument. -/
theorem dyadic_lower (p a b m : PTm n) (hs : Γ ⊢[PRAAx] source a b)
    (h : Γ ⊢[PRAAx] le (b*pw two m) a) :
    Γ ⊢[PRAAx] rationalLE (scaled m (logTwo p))
      (add (fstT (sample p a b)) (fraction (num 4+two*m) (unit p))) := by
  let x := sample p (pw two m) (pw one m)
  let y := natScale m (GaussianHarmonicLogarithmName.sample p two one)
  let U := unit p
  let E := two+two*m
  have hU := unit_positive (Γ := Γ) p
  have twoOne : Γ ⊢[PRAAx] source two one := .andI (Common.one_le_succ one) (le_refl one)
  have dist : Γ ⊢[PRAAx] distanceBounded y x E U :=
    distance_symmetric x y E U hU (power_comparison p two one m twoOne)
  have e : Γ ⊢[PRAAx] fstT y ≐ scaled m (logTwo p) :=
    (real_scale (Γ := Γ) m (GaussianHarmonicLogarithmName.sample p two one)).eqTrans
      (RationalAlgebra.multiply_congr (.eqRefl _) (harmonic_coordinate p two one))
  have scalar := GaussianNamedPositiveExponentialOrder.scalar_coordinate_distance y x E U hU dist
  have cost : Γ ⊢[PRAAx] rationalLE (scaled m (logTwo p)) (add (fstT x) (fraction E U)) :=
    order_of_upper _ _ _ _ hU
      (upper_of_radius _ _ _ _ (radius_congr e (.eqRefl _) (.eqRefl _) (.eqRefl _) scalar))
  have order : Γ ⊢[PRAAx] le (pw two m*b) (pw one m*a) :=
    le_congr (mul_comm _ _).eqSymm
      ((Common.mul_one_right a).eqSymm.eqTrans
        ((congrMul (.eqRefl _) (pw_base_one m).eqSymm).eqTrans (mul_comm _ _))) h
  have cmp := sample_order p (pw two m) (pw one m) a b
    (GaussianHarmonicLogarithmPower.power_source two one m twoOne) hs order
  have sum : Γ ⊢[PRAAx] add (add (fstT (sample p a b)) (fraction two U)) (fraction E U) ≐
      add (fstT (sample p a b)) (fraction (num 4+two*m) U) :=
    (RationalAlgebra.add_associative _ _ _).eqTrans
      (RationalAlgebra.add_congr (.eqRefl _)
        ((same_fraction_add _ _ _ hU).eqTrans
          (RationalNonnegativePowers.fraction_congr (by dsimp only [E]; ipra_ring) (.eqRefl U))))
  exact RationalArgmin.transitive cost (rationalLE_congr (.eqRefl _) sum
    (GaussianRationalSyntheticBounds.add_monotone _ _ _ _ cmp (RationalArgmin.reflexive _)))

theorem inverse_dyadic_upper (p a b m : PTm n) (hs : Γ ⊢[PRAAx] source a b)
    (h : Γ ⊢[PRAAx] le (a*pw two m) b) :
    Γ ⊢[PRAAx] rationalLE (fstT (sample p a b))
      (add (negative (scaled m (logTwo p))) (fraction (num 4+two*m) (unit p))) := by
  have source' := GaussianHarmonicLogarithmPower.power_source (Γ := Γ) one two m
    (.andI (le_refl one) (Common.one_le_succ one))
  have order : Γ ⊢[PRAAx] le (a*pw two m) (b*pw one m) :=
    le_congr (.eqRefl _) ((congrMul (.eqRefl _) (pw_base_one m)).eqTrans (Common.mul_one_right _)).eqSymm h
  have first := sample_order p a b _ _ hs source' order
  have second := power_order (Γ := Γ) p one two m (.andI (le_refl one) (Common.one_le_succ one))
  have hp := unit_positive (Γ := Γ) p
  have err : Γ ⊢[PRAAx] add (fraction (two+two*m) (unit p)) (fraction two (unit p)) ≐
      fraction (num 4+two*m) (unit p) :=
    (same_fraction_add _ _ _ hp).eqTrans
      (by ipra_congr (fraction (var 0) (var 1) : PTm 2) with [by ipra_ring, Prf.eqRefl (unit p)])
  let Q := GammaEulerConstantName.mesh (clock p)
  have inv : Γ ⊢[PRAAx] scaled m (interval one two Q) ≐ negative (scaled m (logTwo p)) :=
    (RationalAlgebra.multiply_congr (.eqRefl (fraction m one)) (interval_inverse two one Q)).eqTrans
      (RationalAlgebra.multiply_negative _ _)
  have rhs := (RationalAlgebra.add_associative (scaled m (interval one two Q)) _ _).eqTrans
    (RationalAlgebra.add_congr inv err)
  exact RationalArgmin.transitive first (rationalLE_congr (.eqRefl _) rhs
    (GaussianRationalSyntheticBounds.add_monotone _ _ _ _ second (RationalArgmin.reflexive _)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskDyadicLog
