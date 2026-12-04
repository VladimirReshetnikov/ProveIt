import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Bounds.NonprincipalScaledHarmonicExponential
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedExponentialFoldComparison
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalMeanFreeTable
import IPRADerivations.Analysis.Exponential.PositiveAxis.FiniteEstimates.GaussianPositiveExponentialTermBound
import IPRADerivations.Analysis.FiniteOperations.FiniteSums.GaussianPositiveRadiusFiniteSum

/-! A finite exponential tail is paid by evaluating a positive
majorant at a larger radial argument. The row retains its original
harmonic mesh and reciprocal anchor power. -/

set_option autoImplicit false
set_option maxHeartbeats 140000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalWeightedExponentialTail

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (canonical qadd qmul qmul_canonical positive_product)
open GaussianRationalMetric (bounded distanceBounded qnegative)
open GaussianRationalReciprocal (bounded_power bounded_product bounded_product_one_left bounded_negative bound_congr power)
open GaussianRationalSyntheticDivision (qsub_congr qmul_congr qadd_sub_cancel)
open GaussianRationalPowerAlgebra (qmul_commutative power_product qmul_shuffle)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_represents radius_bounded)
open GaussianRationalPolynomialExponential (scalarBody scalarSum inverseFactorial)
open GaussianScalarExponentialDiagonal (coefficient coefficient_canonical)
open GaussianRationalExponentialTail (scalarPrefix shiftedBody tail data body_at prefix_split subst_data)
open GaussianPositiveRealArithmetic (positive natural_representation positive_from_representation)
open GaussianPositiveRadiusFiniteSum (boundBy rowBounds)
open GaussianPositiveExponentialProduct (positive_coefficient scalar_le_add)
open GaussianPositiveExponentialTermBound (positive_prefix positive_suffix)
open GaussianPositiveAxisBound (bounded_iff_scalar_le)
open GaussianRationalFiniteSum (sum sum_canonical)
open RationalGaussianEmbedding (native)
open RationalGaussianRealPart (real_add)
open RationalCubeMidpoint (fraction fraction_represents)
open RationalArgmin (rationalLE rationalLE_congr transitive denominator_positive)
open RationalSupMetric (denominatorOf)
open RetainedExponentialFoldComparison (finiteWeight)
open RetainedTaylorAnchorFold (reciprocal)
open QuarticTaylorCoefficientProgram (negativeLog)
open GaussianRationalNaturalScale (natScale natScale_as_product)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianRationalMatrixFiniteSums (minusOne negative_as_minusOne)
open PrincipalMeanFreeTable (natural_radius)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem same_radius (z : PTm n) (hc : Γ ⊢[PRAAx] canonical z) (hz : Γ ⊢[PRAAx] positive z) :
    Γ ⊢[PRAAx] boundBy z z := by
  let D := denominatorOf (fstT z)
  let A := GaussianPositiveRealArithmetic.numerator (fstT z)
  have hD : Γ ⊢[PRAAx] le one D := denominator_positive (fstT z)
  have rep := natural_representation (fstT z) hz.andE₂
  have rd := fraction_represents A D hD
  have order := GaussianRationalMetric.comparison_of_cleared _ _ _ _ _ _ hD hD rep rd
    (le_congr (.eqRefl _) (mul_comm D A) (le_refl (D*A)))
  exact .andI hz ((bounded_iff_scalar_le z A D hc hz hD).iffMpr order)

private theorem radius_for_bound (z A D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] bounded z A D) : Γ ⊢[PRAAx] boundBy z (radiusPoint A D) := by
  let x := radiusPoint A D
  have rep : Γ ⊢[PRAAx] GaussianRationalHorner.represents x (native (ZT.ofNat A)) D := radius_represents A D hD
  exact GaussianPositiveRadiusFiniteSum.from_representation z x A D hD
    (positive_from_representation x A D (GaussianRationalHorner.ofGaussian_canonical _ _ hD) hD rep)
    (GaussianRationalHorner.scalar_congr (.eqRefl _) (by
      apply ZT.derive
      simp only [native, ComplexLogarithmRemainder.eval_re_code]) (.eqRefl _) rep.andE₁) h

private theorem contracting_power (u V R D i : PTm n) (hR : Γ ⊢[PRAAx] le one R)
    (hVR : Γ ⊢[PRAAx] le V R) (hu : Γ ⊢[PRAAx] bounded u V R) :
    Γ ⊢[PRAAx] bounded (power u (D+i)) (pw V D) (pw R D) := by
  have phase := bounded_power u V R (D+i) hR hu
  refine bounded_radius_mono _ _ _ _ _ (pw_one_le hR (D+i)) (pw_one_le hR D) ?_ phase
  have eV := pw_add (Γ := Γ) V D i
  have eR := pw_add (Γ := Γ) R D i
  exact le_congr
    ((by ipra_ring : Γ ⊢[PRAAx] (pw V D*pw R D)*pw V i ≐ (pw V D*pw V i)*pw R D).eqTrans
      (congrMul eV.eqSymm (.eqRefl _)))
    ((by ipra_ring : Γ ⊢[PRAAx] (pw V D*pw R D)*pw R i ≐ pw V D*(pw R D*pw R i)).eqTrans
      (congrMul (.eqRefl _) eR.eqSymm)) (mul_le_mul_left (pw V D*pw R D) (pw_le_pw i hVR))

private theorem scaled_coefficient (u x j : PTm n) :
    Γ ⊢[PRAAx] coefficient (qmul u x) j ≐ qmul (power u j) (coefficient x j) :=
  (qmul_congr (.eqRefl _) (power_product u x j)).eqTrans
    ((qmul_associative _ _ _).eqSymm.eqTrans
      ((qmul_congr (qmul_commutative _ _) (.eqRefl _)).eqTrans (qmul_associative _ _ _)))

private theorem majorant_tail (x D L S : PTm n) (hx : Γ ⊢[PRAAx] positive x)
    (hs : Γ ⊢[PRAAx] rationalLE (fstT (scalarPrefix x (D+L))) (fraction S one)) :
    Γ ⊢[PRAAx] bounded (tail x D L) S one := by
  let U := scalarPrefix x D
  let T := tail x D L
  have c : Γ ⊢[PRAAx] canonical T := sum_canonical shiftedBody L (data x D)
  have hTail := positive_suffix x D L hx
  have e₀ := (prefix_split (Γ := Γ) x D L).eqTrans (GaussianRationalLinearProduct.qadd_commutative U T)
  have e := (congrFst e₀).eqTrans (real_add T U)
  have compare := scalar_le_add (fstT T) (fstT U) c.andE₂.andE₁ (positive_prefix x D hx).andE₂
  exact (bounded_iff_scalar_le T S one c hTail (le_refl one)).iffMpr
    (transitive (rationalLE_congr (.eqRefl _) e.eqSymm compare) hs)

/-- This finite tail payment is uniform in the later truncation.
The contraction factor is raised only to the first omitted degree. -/
theorem contracted_tail (u x V R D L S : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hVR : Γ ⊢[PRAAx] le V R) (hu : Γ ⊢[PRAAx] bounded u V R)
    (hx : Γ ⊢[PRAAx] positive x)
    (hs : Γ ⊢[PRAAx] rationalLE (fstT (scalarPrefix x (D+L))) (fraction S one)) :
    Γ ⊢[PRAAx] bounded (tail (qmul u x) D L) (pw V D*S) (pw R D) := by
  let B := radiusPoint (pw V D) (pw R D)
  let z := data (qmul u x) D
  let y := data x D
  let f := shiftedBody
  let g := GaussianRationalFiniteSum.multiplyBody shiftedBody
  have rows : Γ ⊢[PRAAx] rowBounds f g L z (pairT B y) := by
    refine .allI (.impI ?_)
    let s (v : PTm n) := Syn.shift v
    let i : PTm (n+1) := var 0
    let Δ := lt i (s L) :: Γ.map Fm.shift
    have hus : Δ ⊢[PRAAx] bounded (s u) (s V) (s R) := by
      simpa only [Δ,s,Syn.shift,Fm.shift,GaussianRationalMetric.subst_bounded] using hu.shift.wk
    have hxs : Δ ⊢[PRAAx] positive (s x) := by
      simpa only [Δ,s,Syn.shift,Fm.shift,GaussianPositiveRealArithmetic.subst_positive] using hx.shift.wk
    have hp := contracting_power (s u) (s V) (s R) (s D) i (Order.shift_one_le hR).wk (Order.shift_le hVR).wk hus
    have dia := radius_for_bound _ _ _ (pw_one_le (Order.shift_one_le hR).wk (s D)) hp
    let a := coefficient (s x) (s D+i)
    have pos := positive_coefficient (s x) (s D+i) hxs
    have term := same_radius a (coefficient_canonical _ _) pos
    have prod := GaussianPositiveRadiusFiniteSum.multiply_bound _ _ _ _ dia term
    have l := (body_at (Γ := Δ) (qmul (s u) (s x)) (s D) i).eqTrans (scaled_coefficient (s u) (s x) (s D+i))
    have r := (GaussianRationalFiniteSum.multiply_body_at (Γ := Δ) shiftedBody
      (radiusPoint (pw (s V) (s D)) (pw (s R) (s D))) i (data (s x) (s D))).eqTrans
      (qmul_congr (.eqRefl _) (body_at (s x) (s D) i))
    simpa only [Δ,s,i,z,y,f,g,B,Syn.shift,subst_data,GaussianRationalHorner.subst_qmul,subst_pairT,
      GaussianDominantPairAlgebra.subst_radiusPoint,subst_ap2,pw] using
      GaussianPositiveRadiusFiniteSum.bound_congr l.eqSymm r.eqSymm prod
  have bound := GaussianPositiveRadiusFiniteSum.sum_bound _ _ _ _ _ rows
  have product := GaussianRationalFiniteSum.sum_multiply (Γ := Γ) f B L y
  have major := majorant_tail x D L S hx hs
  have act := GaussianPositiveRadiusFiniteSum.bound_congr (.eqRefl _) product bound
  have hD : Γ ⊢[PRAAx] le one (pw R D) := pw_one_le hR D
  have total := bounded_product _ _ _ _ _ _ hD (le_refl one)
    (GaussianDominantPairAlgebra.radius_bounded (pw V D) (pw R D) hD) major
  let N := pw V D*S
  let F := pw R D
  let rad := qmul B (tail x D L)
  have order := (bounded_iff_scalar_le rad N F (qmul_canonical _ _) act.andE₁ hD).iffMp
    (bound_congr (.eqRefl _) (.eqRefl _) (Common.mul_one_right F) total)
  have larger := GaussianPositiveRadiusFiniteSum.enlarge_radius _ _ _ N F zero one act hD (le_refl one)
    (fraction_represents N F hD) (RationalValueBounds.upper_of_order _ _ zero one order)
  exact bound_congr (.eqRefl _) (by dsimp only [N,F]; ipra_ring) (Common.mul_one_right F) larger

theorem minus_one_code :
    Γ ⊢[PRAAx] (minusOne : PTm n) ≐ GaussianRationalHorner.ofGaussian
      (ComplexLogarithmRemainder.code ⟨zero,one⟩ (ZT.ofNat zero)) one := by
  let a : PTm n := ComplexLogarithmRemainder.code ⟨zero,one⟩ (ZT.ofNat zero)
  let b : PTm n := ComplexLogarithmRemainder.oneCode
  have ha : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (ComplexLogarithmRemainder.neg b) a := by
    apply GaussianRootAlgebra.equal_of_values
    · simp only [a,b,GaussianRootAlgebra.re_neg,GaussianRootAlgebra.re_one,
        ComplexLogarithmRemainder.eval_re_code]
      simp only [ZT.toZ, Q.mk_zero, Q.mk_one, map_zero, map_one, zero_sub]
    · simp only [a,b,GaussianRootAlgebra.im_neg,GaussianRootAlgebra.im_one,
        ComplexLogarithmRemainder.eval_im_code,ZT.toZ_ofNat,neg_zero]
      ipra_simps
  have hb : Γ ⊢[PRAAx] GaussianRationalHorner.represents (minusOne : PTm n) a one :=
    GaussianRationalHorner.represents_congr (.eqRefl _) ha (.eqRefl _)
      (GaussianRationalMetric.qnegative_represents _ b one
        (GaussianRationalHorner.ofGaussian_represents b one (le_refl _)))
  exact GaussianRationalHorner.canonical_unique _ _ a one
    (GaussianRationalMetric.qnegative_canonical _)
    (GaussianRationalHorner.ofGaussian_canonical _ _ (le_refl _)) (le_refl _) hb
    (GaussianRationalHorner.ofGaussian_represents _ _ (le_refl _))

private theorem exponential_input_scaled (p N R z : PTm n) (hR : Γ ⊢[PRAAx] le one R) :
    Γ ⊢[PRAAx] qmul (qmul (radiusPoint one R) (qnegative z)) (natScale R (ComplexPhase.logSample p N)) ≐
      qmul (negativeLog p N) z := by
  let l := ComplexPhase.logSample p N
  let f := radiusPoint one R
  let r := radiusPoint R one
  let q := qnegative z
  have x : Γ ⊢[PRAAx] natScale R l ≐ qmul r l :=
    (natScale_as_product R l).eqTrans (qmul_congr (natural_radius R) (.eqRefl _))
  have cancel : Γ ⊢[PRAAx] qmul f r ≐ GaussianRationalSyntheticDivision.qone :=
    GaussianRationalTravelScaling.inverse_radius R one hR (le_refl _)
  have exp : Γ ⊢[PRAAx] qmul (qmul f q) (natScale R l) ≐ qmul q l :=
    (qmul_congr (.eqRefl _) x).eqTrans ((qmul_shuffle _ _ _ _).eqTrans
      ((qmul_congr cancel (.eqRefl _)).eqTrans ((qmul_commutative _ _).eqTrans
        (qmul_one_right _ (qmul_canonical _ _)))))
  have read : Γ ⊢[PRAAx] qmul (minusOne : PTm n) l ≐ negativeLog p N :=
    qmul_congr minus_one_code (.eqRefl _)
  have swap : Γ ⊢[PRAAx] qmul (qmul (minusOne : PTm n) z) l ≐ qmul (qmul minusOne l) z :=
    (qmul_associative _ _ _).eqTrans
      ((qmul_congr (.eqRefl _) (qmul_commutative _ _)).eqTrans (qmul_associative _ _ _).eqSymm)
  exact exp.eqTrans ((qmul_congr (negative_as_minusOne z) (.eqRefl _)).eqTrans
    (swap.eqTrans (qmul_congr read (.eqRefl _))))

/-- Replacing a later finite Taylor degree by the original degree
costs the amplified row bound, including the exact reciprocal power. -/
theorem finite_weight_distance (p A V R d L z N : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hR : Γ ⊢[PRAAx] le one R)
    (hVR : Γ ⊢[PRAAx] le V R) (hz : Γ ⊢[PRAAx] bounded z V one) :
    Γ ⊢[PRAAx] distanceBounded (finiteWeight A p (d+L) z N) (finiteWeight A p d z N)
      (pw V (succ d)*pw N R) (pw N A*pw R (succ d)) := by
  let l := ComplexPhase.logSample p N
  let u := qmul (radiusPoint one R) (qnegative z)
  let x := natScale R l
  let w := qmul (negativeLog p N) z
  let D := succ d
  let q := reciprocal A N
  have cap := bounded_product_one_left hR (bounded_negative z V one (le_refl _) hz) (radius_bounded one R hR)
  have hu : Γ ⊢[PRAAx] bounded u V R :=
    bound_congr (qmul_commutative _ _) (Common.mul_one_right V) (.eqRefl _) cap
  have hl := NonprincipalHarmonicExponentialBound.mesh_log_positive N (GammaEulerConstantName.mesh p) hN
  have hx := GaussianPositiveRealArithmetic.positive_congr (natScale_as_product R l).eqSymm
    (GaussianPositiveRealArithmetic.positive_multiply _ _
      (GaussianPositiveRealArithmetic.positive_natural R) hl)
  have scalar := NonprincipalScaledHarmonicExponential.mesh_log_scaled_scalar_sum_order N
    (GammaEulerConstantName.mesh p) (d+L) R hN (GammaEulerConstantName.mesh_positive p)
  have later (y : PTm n) : Γ ⊢[PRAAx] scalarPrefix y (D+L) ≐ scalarSum y (d+L) :=
    GaussianRationalFiniteSum.sum_index_congr scalarBody (succ_add d L) (.eqRefl y)
  have hs := rationalLE_congr (congrFst (later x)).eqSymm (.eqRefl _) scalar
  have tail := contracted_tail u x V R D L (pw N R) hR hVR hu hx hs
  have read := exponential_input_scaled p N R z hR
  have tail_eq : Γ ⊢[PRAAx] GaussianRationalExponentialTail.tail (qmul u x) D L ≐
      GaussianRationalExponentialTail.tail w D L := by
    ipra_congr (GaussianRationalExponentialTail.tail (var 0) (var 1) (var 2) : PTm 3)
      with [read, .eqRefl D, .eqRefl L]
  have err := bound_congr (tail_eq.eqTrans ((GaussianRationalExponentialTail.prefix_difference w D L).eqSymm.eqTrans
    (qsub_congr (later w) (.eqRefl _)))) (.eqRefl _) (.eqRefl _) tail
  have hA := pw_one_le hN A
  exact bound_congr (.eqRefl _) (one_mul _) (.eqRefl _)
    (distance_mul_left hA (pw_one_le hR D) (GaussianRationalDivisionByNatural.inverse_bound (pw N A) hA) err)

/-- The weighted row pays a dyadic tolerance without a factorial
condition on the length of the logarithm argument. -/
theorem finite_weight_paid (p A V R d L z N s : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hR : Γ ⊢[PRAAx] le one R)
    (hVR : Γ ⊢[PRAAx] le V R) (hz : Γ ⊢[PRAAx] bounded z V one)
    (hpay : Γ ⊢[PRAAx] le ((pw V (succ d)*pw N R)*GaussianCoefficientNameBounds.unit s)
      (pw N A*pw R (succ d))) :
    Γ ⊢[PRAAx] distanceBounded (finiteWeight A p (d+L) z N) (finiteWeight A p d z N)
      one (GaussianCoefficientNameBounds.unit s) :=
  distance_radius_mono _ _ _ _ _ _ (positive_product _ _ (pw_one_le hN A) (pw_one_le hR (succ d)))
    (GaussianCoefficientNameBounds.unit_positive s)
    (le_congr (.eqRefl _) (one_mul _).eqSymm hpay) (finite_weight_distance p A V R d L z N hN hR hVR hz)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalWeightedExponentialTail
