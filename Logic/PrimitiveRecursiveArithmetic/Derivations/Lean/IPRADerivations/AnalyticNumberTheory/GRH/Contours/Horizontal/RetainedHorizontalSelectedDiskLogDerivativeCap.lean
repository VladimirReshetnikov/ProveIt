import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalSelectedDiskLogMean
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalLogDerivativeMean

/-! The same actual positive polynomial observations give the norm
cap on its signed finite coefficient derivative. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalSelectedDiskLogDerivativeCap

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr length)
open GaussianRationalHorner (canonical evaluate qmul subst_canonical subst_evaluate subst_qmul)
open GaussianRationalMetric (bounded distanceBounded qnormSq subst_qnormSq)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalPowerAlgebra (qmul_commutative unit_bounded)
open GaussianRationalFiniteSum (sum sum_canonical)
open GaussianRationalCoefficientRecursion (inversePoint)
open GaussianBalancedRadiusSyntax (unit unit_positive)
open GaussianRationalDyadicOrbit (rotation rotation_unit)
open GaussianEuclideanDistanceName (fraction fraction_represents subst_fraction)
open GaussianPositiveRadiusFiniteSum (boundBy enlarge_radius)
open GaussianPositiveRealArithmetic (sign sign_congr subst_sign)
open RationalGaussianEmbedding (embed subst_embed)
open RationalGaussianRealPart (realBody embedBody real_sum embed_sum real_product)
open RationalArgmin (rationalLE rationalLE_congr denominator_positive)
open CountedDiskPoissonPositiveData (nonnegativeRows)
open CountedDiskPoissonGeometricError (samples sampleCount subst_samples subst_sampleCount)
open CountedDiskRationalOrbitRows (orbit_entry_unit)
open CountedDiskBlaschkeCircularMean (evaluationBody evaluation_at)
open RetainedHorizontalSelectedDiskLogTable (affineProduct)
open RetainedHorizontalSelectedDiskLogDeficit (deficit degree deficit_length deficit_nonnegative)
open RetainedHorizontalSelectedDiskLogMean (center_charge_cap paid_orbit_charge_bound_of_center)
open RetainedHorizontalLogDerivativeReproduction (kernelDegree paidMeanExact paid_exact_mean)
open RetainedHorizontalLogDerivativeMonomial (level precision)
open RetainedHorizontalLogDerivativePolynomial (coefficientCap reserve derivative)
open RetainedHorizontalLogDerivativeKernel (kernel)
open RetainedHorizontalLogDerivativeMean (weightBody weightedMean unweightedMean weighted_mean_bound weighted_mean_bound_sharp)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def realTable (S C N : PTm n) : PTm n :=
  sequence (realBody evaluationBody) N (pairT C S)
ipra_subst realTable

theorem real_at (S C N i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (realTable S C N) i ≐ fstT (evaluate C (entry S i)) := by
  have read := sequence_decode (Γ := Γ) (realBody evaluationBody) (x := pairT C S) hi
  have shape : inst2 (realBody evaluationBody) i (pairT C S) =
      fstT (inst2 evaluationBody i (pairT C S)) := by simp [realBody,inst2]
  rw [shape] at read
  exact read.eqTrans (congrFst (evaluation_at C S i))

private theorem inverse_embedded (N : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] inversePoint N ≐ embed (fraction one N) :=
  GaussianRationalHorner.canonical_unique _ _ _ N
    (GaussianRationalHorner.ofGaussian_canonical _ _ hN) (RationalGaussianEmbedding.embed_canonical _) hN
    (GaussianRationalHorner.ofGaussian_represents _ _ hN)
    (RationalGaussianEmbedding.embed_from_representation _ _ _ (fraction_represents one N hN))

private theorem subst_kernel {m : ℕ} (σ : Fin n → PTm m) (ξ z : PTm n) :
    Syn.subst σ (kernel ξ z) = kernel (Syn.subst σ ξ) (Syn.subst σ z) := by
  simp [kernel, GaussianDominantPairAlgebra.subst_radiusPoint,
    GaussianRationalReciprocal.subst_reciprocal, two, one]

private theorem weighted_at (S X z i : PTm n) :
    Γ ⊢[PRAAx] inst2 RetainedHorizontalLogDerivativeMean.weightedBody i
      (RetainedHorizontalLogDerivativeMean.weightedData S X z) ≐
        qmul (kernel (entry S i) z) (embed (entry X i)) := by
  simp only [RetainedHorizontalLogDerivativeMean.weightedBody, RetainedHorizontalLogDerivativeMean.weightedData,
    inst2, subst_qmul, subst_kernel, subst_entry, subst_embed, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  let p := snd_pair (Γ := Γ) S (pairT X z)
  apply qmul_congr
  · ipra_congr (kernel (entry (var 0) (var 1)) (var 2) : PTm 3)
      with [fst_pair _ _, .eqRefl i, p.sndE] using [subst_kernel]
  · ipra_congr (embed (entry (var 0) (var 1)) : PTm 2) with [p.fstE, .eqRefl i]

/-- The exact derivative kernel mean consumes the scalar readings of
the very same finite polynomial and rational orbit. -/
theorem weighted_mean_readback (a T d z C J : PTm n) :
    let X := realTable (samples a T) C (sampleCount a)
    Γ ⊢[PRAAx] weightedMean a T X z ≐ RetainedHorizontalLogDerivativeReproduction.orbitMean a T d z C J := by
  let S := samples a T
  let N := sampleCount a
  let X := realTable S C N
  let P := RetainedHorizontalLogDerivativeMean.weightedData S X z
  let Q := RetainedHorizontalLogDerivativePolynomial.data S d z C J
  have read : Γ ⊢[PRAAx] sum RetainedHorizontalLogDerivativeMean.weightedBody N P ≐
      sum RetainedHorizontalLogDerivativeReproduction.orbitBody N Q := by
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ N _ _ (.allI (.impI ?_))
    let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
    let U := Syn.shift S
    let L := Syn.shift N
    let A := Syn.shift C
    let D := Syn.shift d
    let B := Syn.shift J
    let Z := Syn.shift z
    let i : PTm (n+1) := var 0
    have lhs := (weighted_at (Γ := Δ) U (realTable U A L) Z i).eqTrans
      (qmul_congr (.eqRefl _) (RationalGaussianRealPart.embed_congr (real_at U A L i Prf.hyp0)))
    have rhs := RetainedHorizontalLogDerivativeReproduction.orbit_at (Γ := Δ) U D Z A B i
    simpa only [Δ, U, L, A, D, B, Z, i, P, Q, X, Syn.shift, subst_realTable,
      RetainedHorizontalLogDerivativeMean.subst_weightedData, RetainedHorizontalLogDerivativePolynomial.subst_data]
      using lhs.eqTrans rhs.eqSymm
  exact qmul_congr (inverse_embedded N (unit_positive _)).eqSymm read

private theorem recode_identity (r : PTm n) (hr : Γ ⊢[PRAAx] RationalNormalForm.wellFormed r) :
    Γ ⊢[PRAAx] RationalArithmetic.recode r ≐ r :=
  RationalFiniteSum.canonical_equal _ _ _ _ _ _ (RationalArithmetic.recode_guard _) hr
    (RationalArithmetic.recode_value _) (RationalRepresentations.represents_self _)
    (denominator_positive _) (denominator_positive _) (by apply ZT.derive; rfl)

/-- The mean of the scalar readings has exactly the real coordinate
already bounded by the original centered mean theorem. -/
theorem unweighted_mean_readback (a T C : PTm n) :
    let X := realTable (samples a T) C (sampleCount a)
    Γ ⊢[PRAAx] fstT (unweightedMean a X) ≐ fstT (RetainedHorizontalSelectedDiskLogMean.orbitMean a T C) := by
  let S := samples a T
  let N := sampleCount a
  let X := realTable S C N
  let e := evaluationBody
  let W := sum e N (pairT C S)
  let q := fraction one N
  have hN : Γ ⊢[PRAAx] le one N := unit_positive _
  have read : Γ ⊢[PRAAx] sum weightBody N X ≐ sum (embedBody (realBody e)) N (pairT C S) := by
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ N _ _ (.allI (.impI ?_))
    let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
    let U := Syn.shift S
    let A := Syn.shift C
    let L := Syn.shift N
    let i : PTm (n+1) := var 0
    have left : Δ ⊢[PRAAx] inst2 weightBody i (realTable U A L) ≐ embed (fstT (evaluate A (entry U i))) := by
      simp only [weightBody, inst2, subst_embed, subst_entry, Syn.subst_var,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      exact RationalGaussianRealPart.embed_congr (real_at U A L i Prf.hyp0)
    have right : Δ ⊢[PRAAx] inst2 (embedBody (realBody e)) i (pairT A U) ≐
        embed (fstT (evaluate A (entry U i))) := by
      have shape : inst2 (embedBody (realBody e)) i (pairT A U) =
          embed (fstT (inst2 e i (pairT A U))) := by simp [embedBody, realBody, inst2]
      rw [shape]
      exact RationalGaussianRealPart.embed_congr (congrFst (evaluation_at A U i))
    simpa only [Δ, U, A, L, i, X, Syn.shift, subst_pairT, subst_realTable] using left.eqTrans right.eqSymm
  have real : Γ ⊢[PRAAx] sum weightBody N X ≐ embed (fstT W) :=
    read.eqTrans ((embed_sum (realBody e) N (pairT C S)).eqSymm.eqTrans
      (RationalGaussianRealPart.embed_congr (real_sum e N (pairT C S)).eqSymm))
  have hW : Γ ⊢[PRAAx] RationalNormalForm.wellFormed (fstT W) := (sum_canonical _ _ _).andE₂.andE₁
  have evaluateMean : Γ ⊢[PRAAx] fstT (unweightedMean a X) ≐ RationalArithmetic.multiply (fstT W) q :=
    (congrFst ((qmul_congr (.eqRefl _) real).eqTrans
      (qmul_commutative (embed q) (embed (fstT W))))).eqTrans
      ((real_product (embed (fstT W)) q).eqTrans
        (RationalAlgebra.multiply_congr ((fst_pair _ _).eqTrans (recode_identity _ hW)) (.eqRefl _)))
  have other : Γ ⊢[PRAAx] fstT (RetainedHorizontalSelectedDiskLogMean.orbitMean a T C) ≐
      RationalArithmetic.multiply (fstT W) q :=
    (congrFst ((qmul_congr (inverse_embedded N hN) (.eqRefl W)).eqTrans (qmul_commutative (embed q) W))).eqTrans
      (real_product W q)
  exact evaluateMean.eqTrans other.eqSymm

/-- The remaining physical input is an upper norm bound on the actual
normalized affine product at all points on the unit circle. -/
def affineBoundaryCap (J R B : PTm n) (top : Bool) : Fm PTm n := .all
  ((canonical (var 0) ⋏ qnormSq (var 0) ≐ fraction one one) ⟶
    bounded (affineProduct (Syn.shift J) (Syn.shift R) (var 0) top) (unit (Syn.shift B)) one)

private theorem subst_affineProduct {m : ℕ} (σ : Fin n → PTm m) (J R ξ : PTm n) (top : Bool) :
    Syn.subst σ (affineProduct J R ξ top) =
      affineProduct (Syn.subst σ J) (Syn.subst σ R) (Syn.subst σ ξ) top := by
  simp [affineProduct]

@[simp] theorem subst_affineBoundaryCap {m : ℕ} (σ : Fin n → PTm m) (J R B : PTm n) (top : Bool) :
    Fm.subst (affineBoundaryCap J R B top) σ =
      affineBoundaryCap (Syn.subst σ J) (Syn.subst σ R) (Syn.subst σ B) top := by
  simp [affineBoundaryCap, subst_affineProduct, Syn.subst_shift, Syn.shift_subst]

private theorem affine_cap_at (J R B ξ : PTm n) (top : Bool)
    (h : Γ ⊢[PRAAx] affineBoundaryCap J R B top)
    (u : Γ ⊢[PRAAx] canonical ξ ⋏ qnormSq ξ ≐ fraction one one) :
    Γ ⊢[PRAAx] bounded (affineProduct J R ξ top) (unit B) one := by
  have read : Γ ⊢[PRAAx] (canonical ξ ⋏ qnormSq ξ ≐ fraction one one) ⟶
      bounded (affineProduct J R ξ top) (unit B) one := by
    simpa only [affineBoundaryCap, Fm.subst_imp, Fm.subst_and, Fm.subst_eq, subst_canonical, subst_qnormSq, subst_fraction, subst_affineProduct,
      GaussianRationalMetric.subst_bounded, GaussianBalancedRadiusSyntax.subst_unit, Syn.subst_var,
      Syn.inst_zero, Syn.subst_inst_shift, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using h.allE ξ
  exact .impE read u

private theorem subst_deficit {m : ℕ} (σ : Fin n → PTm m) (J R B : PTm n) (top : Bool) :
    Syn.subst σ (deficit J R B top) = deficit (Syn.subst σ J) (Syn.subst σ R) (Syn.subst σ B) top := by
  simp [deficit]

def boundaryNonnegative (C : PTm n) : Fm PTm n := .all
  ((canonical (var 0) ⋏ qnormSq (var 0) ≐ fraction one one) ⟶
    sign (fstT (evaluate (Syn.shift C) (var 0))))

ipra_subst boundaryNonnegative [subst_sign, Syn.subst_shift, Syn.shift_subst]

theorem nonnegative_boundary_table_of_circle (a T C : PTm n)
    (h : Γ ⊢[PRAAx] boundaryNonnegative C) :
    Γ ⊢[PRAAx] nonnegativeRows (realTable (samples a T) C (sampleCount a)) (sampleCount a) := by
  let S := samples a T
  let N := sampleCount a
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
  let A := Syn.shift a
  let P := Syn.shift T
  let U := Syn.shift C
  let V := samples A P
  let M := sampleCount A
  let i : PTm (n+1) := var 0
  let ξ := entry V i
  have hi : Δ ⊢[PRAAx] lt i M := by
    simpa only [Δ, i, A, N, M, Syn.shift, subst_sampleCount] using
      (Prf.hyp0 : Δ ⊢[PRAAx] lt i (Syn.shift N))
  have guard : Δ ⊢[PRAAx] boundaryNonnegative U := by
    simpa only [U, Fm.shift, Syn.shift, subst_boundaryNonnegative] using h.shift.wk
  have law : Δ ⊢[PRAAx] (canonical ξ ⋏ qnormSq ξ ≐ fraction one one) ⟶
      sign (fstT (evaluate U ξ)) := by
    simpa only [boundaryNonnegative, Fm.subst_imp, Fm.subst_and, Fm.subst_eq, subst_canonical, subst_qnormSq,
      subst_fraction, subst_sign, subst_fstT, subst_evaluate, Syn.subst_var, Syn.inst_zero,
      Syn.subst_inst_shift, PTm.subst_succ, PTm.subst_zero] using guard.allE ξ
  have unit' := orbit_entry_unit (rotation A P) M i hi (rotation_unit A P)
  have data := law.impE unit'
  have final := sign_congr (real_at V U M i hi).eqSymm data
  simpa only [Δ, i, A, P, U, V, M, S, N, Syn.shift, subst_realTable, subst_samples, subst_sampleCount,
    sign, nonnegativeRows] using final

private theorem nonnegative_boundary_table (a T J R B : PTm n) (top : Bool)
    (h : Γ ⊢[PRAAx] affineBoundaryCap J R B top) :
    let C := deficit J R B top
    Γ ⊢[PRAAx] nonnegativeRows (realTable (samples a T) C (sampleCount a)) (sampleCount a) := by
  refine nonnegative_boundary_table_of_circle _ _ _ (.allI (.impI ?_))
  let J' := Syn.shift J
  let R' := Syn.shift R
  let B' := Syn.shift B
  let ξ : PTm (n+1) := var 0
  let Δ := (canonical ξ ⋏ qnormSq ξ ≐ fraction one one) :: Γ.map Fm.shift
  have guard : Δ ⊢[PRAAx] affineBoundaryCap J' R' B' top := by
    simpa only [J', R', B', Fm.shift, Syn.shift, subst_affineBoundaryCap] using h.shift.wk
  have u : Δ ⊢[PRAAx] canonical ξ ⋏ qnormSq ξ ≐ fraction one one := Prf.hyp0
  simpa only [J', R', B', ξ, Δ, Syn.shift, subst_deficit] using
    deficit_nonnegative J' R' B' ξ top (unit_bounded ξ u.andE₂) (affine_cap_at J' R' B' ξ top guard u)

private theorem weighted_mass_cap (U M W B E : PTm n) (hE : Γ ⊢[PRAAx] le one E)
    (h : Γ ⊢[PRAAx] boundBy U (qmul (embed (fraction W one)) M))
    (mass : Γ ⊢[PRAAx] rationalLE (fstT M) (fraction B E)) :
    Γ ⊢[PRAAx] bounded U (W*B) E := by
  let Q : PTm n := fraction W one
  let H := W*B
  let V := qmul (embed Q) M
  have read : Γ ⊢[PRAAx] fstT V ≐ RationalArithmetic.multiply Q (fstT M) :=
    (congrFst (qmul_commutative (embed Q) M)).eqTrans
      ((real_product M Q).eqTrans (RationalAlgebra.multiply_commutative _ _))
  have signQ : Γ ⊢[PRAAx] sign Q :=
    CountedDiskAffineNormMargin.fraction_sign W one (le_refl one)
  have monotone := RationalArithmetic.multiply_monotone Q (fstT M) (fraction B E) signQ mass
  have upperRead : Γ ⊢[PRAAx] RationalArithmetic.multiply Q (fraction B E) ≐ fraction H E :=
    (CountedDiskAffineNormMargin.fraction_mul W B one E (le_refl one) hE).eqTrans
      (RationalNonnegativePowers.fraction_congr (.eqRefl H) (one_mul E))
  have cap := rationalLE_congr read.eqSymm upperRead monotone
  exact GaussianRationalReciprocal.bound_congr (.eqRefl U) (by dsimp only [H]; ipra_ring) (by ipra_ring)
    (enlarge_radius U V _ H E zero one h hE (le_refl one)
      (fraction_represents H E hE) (RationalValueBounds.upper_of_order _ _ _ _ cap))

/-- A cap at the center and nonnegative real samples on the exact orbit
bound the finite polynomial derivative at a 19/20 query. -/
theorem derivative_cap_of_rows (C j B z k : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ succ j)
    (hCenter : Γ ⊢[PRAAx] rationalLE (fstT (evaluate C GaussianRationalHorner.qzero)) (fraction (succ B) one))
    (hRows : let D := kernelDegree C j k
      let a := level D j
      let T := precision D j (coefficientCap C j) (reserve j (succ k))
      Γ ⊢[PRAAx] nonnegativeRows (realTable (samples a T) C (sampleCount a)) (sampleCount a))
    (hz : Γ ⊢[PRAAx] bounded z (num 19) (num 20)) :
    Γ ⊢[PRAAx] bounded (derivative C j z) (one+num 800*succ (succ B)) one := by
  let D := kernelDegree C j k
  let a := level D j
  let T := precision D j (coefficientCap C j) (reserve j (succ k))
  let X := realTable (samples a T) C (sampleCount a)
  let M := unweightedMean a X
  let U := paidMeanExact C j z k
  let B' := succ (succ B)
  let H := num 800*B'
  have readU : Γ ⊢[PRAAx] RetainedHorizontalLogDerivativeReproduction.orbitMean a T D z C j ≐ U :=
    .eqRefl U
  have target : Γ ⊢[PRAAx] boundBy U (qmul (embed (fraction (num 800) one)) M) :=
    GaussianPositiveRadiusFiniteSum.bound_congr ((weighted_mean_readback a T D z C j).eqTrans readU) (.eqRefl _)
      (weighted_mean_bound a T X z hz hRows)
  have mass : Γ ⊢[PRAAx] rationalLE (fstT M) (fraction B' one) :=
    rationalLE_congr (unweighted_mean_readback a T C).eqSymm (.eqRefl _)
      (paid_orbit_charge_bound_of_center C j B k hC hCenter)
  have bound : Γ ⊢[PRAAx] bounded U H one := weighted_mass_cap U M (num 800) B' one (le_refl one) target mass
  have approx : Γ ⊢[PRAAx] distanceBounded U (derivative C j z) one (unit k) :=
    paid_exact_mean C j z k hC hz
  have dist : Γ ⊢[PRAAx] distanceBounded (derivative C j z) U one one :=
    GaussianRationalDistanceOrder.distance_symmetric U (derivative C j z) one one (le_refl one)
      (GaussianRationalDistanceOrder.distance_radius_mono _ _ _ _ _ _ (unit_positive k) (le_refl one)
        (le_congr (one_mul one).eqSymm (one_mul _).eqSymm (unit_positive k)) approx)
  exact GaussianRationalDistanceOrder.norm_from_distance_same (le_refl one) dist bound

/-- The exact positive orbit on the sharper left bin disk turns
a rational mean cap into a derivative cap with the same denominator. -/
theorem derivative_cap_sharp_of_rows (C j A E z k : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ succ j) (hE : Γ ⊢[PRAAx] le one E)
    (pay : Γ ⊢[PRAAx] le E (unit k))
    (hRows : let D := kernelDegree C j k
      let a := level D j
      let T := precision D j (coefficientCap C j) (reserve j (succ k))
      Γ ⊢[PRAAx] nonnegativeRows (realTable (samples a T) C (sampleCount a)) (sampleCount a))
    (hMass : let D := kernelDegree C j k
      let a := level D j
      let T := precision D j (coefficientCap C j) (reserve j (succ k))
      Γ ⊢[PRAAx] rationalLE (fstT (RetainedHorizontalSelectedDiskLogMean.orbitMean a T C)) (fraction A E))
    (hz : Γ ⊢[PRAAx] bounded z (num 18) (num 19)) :
    Γ ⊢[PRAAx] bounded (derivative C j z) (one+num 722*A) E := by
  let D := kernelDegree C j k
  let a := level D j
  let T := precision D j (coefficientCap C j) (reserve j (succ k))
  let X := realTable (samples a T) C (sampleCount a)
  let M := unweightedMean a X
  let U := paidMeanExact C j z k
  have readU : Γ ⊢[PRAAx] RetainedHorizontalLogDerivativeReproduction.orbitMean a T D z C j ≐ U :=
    .eqRefl U
  have target : Γ ⊢[PRAAx] boundBy U (qmul (embed (fraction (num 722) one)) M) :=
    GaussianPositiveRadiusFiniteSum.bound_congr ((weighted_mean_readback a T D z C j).eqTrans readU) (.eqRefl _)
      (weighted_mean_bound_sharp a T X z hz hRows)
  have mass : Γ ⊢[PRAAx] rationalLE (fstT M) (fraction A E) :=
    rationalLE_congr (unweighted_mean_readback a T C).eqSymm (.eqRefl _) hMass
  have norm := weighted_mass_cap U M (num 722) A E hE target mass
  have wide : Γ ⊢[PRAAx] bounded z (num 19) (num 20) :=
    GaussianCoefficientNameBounds.bounded_radius_mono z (num 18) (num 19) (num 19) (num 20)
      (Common.one_le_succ (num 18)) (Common.one_le_succ (num 19))
      (le_of_eq_add (d := one) (by ipra_ring)) hz
  have approx := paid_exact_mean C j z k hC wide
  have dist : Γ ⊢[PRAAx] distanceBounded (derivative C j z) U one E :=
    GaussianRationalDistanceOrder.distance_symmetric U (derivative C j z) one E hE
      (GaussianRationalDistanceOrder.distance_radius_mono _ _ _ _ _ _ (unit_positive k) hE
        (le_congr (one_mul E).eqSymm (one_mul _).eqSymm pay) approx)
  exact GaussianRationalDistanceOrder.norm_from_distance_same hE dist norm

/-- The actual boundary mass and the paid exact derivative kernel give the
log deficit's signed derivative a cap linear in the dyadic norm exponent. -/
theorem derivative_cap (J R B z k : PTm n) (top : Bool) (h : Γ ⊢[PRAAx] affineBoundaryCap J R B top)
    (hz : Γ ⊢[PRAAx] bounded z (num 19) (num 20)) :
    Γ ⊢[PRAAx] bounded (derivative (deficit J R B top) (degree J R B top) z)
      (one+num 800*succ (succ B)) one := by
  exact derivative_cap_of_rows _ _ B z k (deficit_length J R B top) (center_charge_cap J R B top)
    (nonnegative_boundary_table _ _ J R B top h) hz

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalSelectedDiskLogDerivativeCap
