import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Mercator.CountedDiskMercatorSchedule
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Counting.CountedDiskBlaschkeRemainderPolynomial

/-! # The normalized counted-disk remainder uses the same affine factors -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskMercatorNormalization

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length entry_congr)
open GaussianRationalHorner (qadd qmul qzero canonical evaluate subst_qadd subst_qmul subst_qzero)
open GaussianRationalSyntheticDivision (qone subst_qone qone_canonical qadd_congr qmul_congr qsub_congr
  qmul_zero_right qzero_add canonicalCoefficients)
open GaussianRationalMetric (qsub qnegative subst_qsub qnegative_canonical)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalFiniteSum (termsEqual)
open GaussianRationalFiniteProduct (qprod product_split product_congr_bounded offset_at)
open GaussianRationalProductAlgebra (multiplyBody multiply_body_at product_multiply)
open CountedDiskBlaschkeFactorization
  (linearBody linear_at linearProduct denominatorBody denominator_at denominatorProduct)
open CountedDiskBlaschkeRemainderPolynomial (remainderBuffer denominatorBuffer denominator_buffer)
open CountedDiskMercatorSchedule (slopes selected_slope_at outside_slope_at outsideRoots subst_slopes)
open CountedDiskMercatorFactor
  (chartPoint selectedSlope selected_affine outsideSlope outside_affine outsideCut)
open CountedDiskRationalBlaschke (denominator)
open CountedDiskBlaschkeCount (rootRadii)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_chartPoint' {m : ℕ} (σ : Fin n → PTm m) (z : PTm n) :
    Syn.subst σ (chartPoint z) = chartPoint (Syn.subst σ z) := by
  simp [chartPoint, CountedDiskMercatorFactor.circleRadius, GaussianDominantPairAlgebra.radiusPoint,
    GaussianDominantPairAlgebra.radiusNumerator]

def affine (s z : PTm n) : PTm n := qadd qone (qmul s z)

ipra_subst affine

def affineBody : PTm 2 := affine (entry (fstT (var 1)) (var 0)) (sndT (var 1))

theorem affine_at (S z i : PTm n) : Γ ⊢[PRAAx] inst2 affineBody i (pairT S z) ≐ affine (entry S i) z := by
  simp only [inst2, affineBody, subst_affine, subst_entry, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (affine (var 0) (var 1) : PTm 2)
    with [entry_congr (fst_pair S z) (.eqRefl i), snd_pair S z]

def affineProduct (R U z : PTm n) : PTm n :=
  qprod affineBody (length R+length U) (pairT (slopes R U) z)

def outsideBody : PTm 2 := affine (outsideSlope (entry (fstT (var 1)) (var 0))) (sndT (var 1))

theorem outside_at (U z i : PTm n) : Γ ⊢[PRAAx] inst2 outsideBody i (pairT U z) ≐ affine (outsideSlope (entry U i)) z := by
  have substitution {m : ℕ} (σ : Fin 2 → PTm m) (a : PTm 2) :
      Syn.subst σ (outsideSlope a) = outsideSlope (Syn.subst σ a) := by
    simp [outsideSlope, CountedDiskMercatorFactor.circleRadius, GaussianDominantPairAlgebra.radiusPoint,
      GaussianDominantPairAlgebra.radiusNumerator]
  simp only [inst2, outsideBody, subst_affine, substitution, subst_entry, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  unfold outsideSlope
  ipra_congr (affine (qnegative (qmul CountedDiskMercatorFactor.circleRadius
      (GaussianRationalReciprocal.reciprocal (var 0)))) (var 1) : PTm 2)
    with [entry_congr (fst_pair U z) (.eqRefl i), snd_pair U z]
    using [CountedDiskMercatorFactor.circleRadius, GaussianDominantPairAlgebra.radiusPoint,
      GaussianDominantPairAlgebra.radiusNumerator]

def outsideProduct (U z : PTm n) : PTm n := qprod outsideBody (length U) (pairT U z)

theorem product_by_root_lists (R U z : PTm n) : Γ ⊢[PRAAx]
    affineProduct R U z ≐ qmul (denominatorProduct R (length R) (chartPoint z)) (outsideProduct U z) := by
  let S := slopes R U
  let x := pairT S z
  have left : Γ ⊢[PRAAx] qprod affineBody (length R) x ≐ denominatorProduct R (length R) (chartPoint z) := by
    refine product_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    let A := Syn.shift R
    let B := Syn.shift U
    let Z := Syn.shift z
    let i : PTm (n+1) := var 0
    let Δ := lt i (Syn.shift (length R)) :: Γ.map Fm.shift
    have hi : Δ ⊢[PRAAx] lt i (length A) := by
      simpa only [Δ, A, Syn.shift, subst_length] using (Prf.hyp0 : Δ ⊢[PRAAx] _)
    have read := (affine_at (Γ := Δ) (slopes A B) Z i).eqTrans
      ((by
        ipra_congr (affine (var 0) (var 1) : PTm 2)
          with [selected_slope_at A B i hi, .eqRefl Z] :
        Δ ⊢[PRAAx] affine (entry (slopes A B) i) Z ≐ affine (selectedSlope (entry A i)) Z).eqTrans
        ((selected_affine (entry A i) Z).eqTrans (denominator_at A (chartPoint Z) i).eqSymm))
    simpa only [Δ, x, S, A, B, Z, i, Syn.shift, subst_pairT, subst_slopes, subst_chartPoint'] using read
  have right : Γ ⊢[PRAAx] qprod (offB affineBody) (length U) (pairT (length R) x) ≐ outsideProduct U z := by
    refine product_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    let A := Syn.shift R
    let B := Syn.shift U
    let Z := Syn.shift z
    let i : PTm (n+1) := var 0
    let Δ := lt i (Syn.shift (length U)) :: Γ.map Fm.shift
    let j := length A+i
    have hi : Δ ⊢[PRAAx] lt i (length B) := by
      simpa only [Δ, B, Syn.shift, subst_length] using (Prf.hyp0 : Δ ⊢[PRAAx] _)
    have slot := outside_slope_at (Γ := Δ) A B j (le_add_right _ _)
      (LeanProofs.IPRA.Foundations.SequenceComposition.add_lt_left _ hi)
    have slope : Δ ⊢[PRAAx] entry (slopes A B) j ≐ outsideSlope (entry B i) := by
      refine slot.eqTrans ?_
      ipra_congr (outsideSlope (var 0) : PTm 1)
        with [entry_congr (.eqRefl B) (add_monus' _ _)]
        using [outsideSlope, CountedDiskMercatorFactor.circleRadius, GaussianDominantPairAlgebra.radiusPoint,
          GaussianDominantPairAlgebra.radiusNumerator]
    have lift : Δ ⊢[PRAAx] affine (entry (slopes A B) j) Z ≐ affine (outsideSlope (entry B i)) Z := by
      ipra_congr (affine (var 0) (var 1) : PTm 2) with [slope, .eqRefl Z]
    have read := (offset_at affineBody (length A) i (pairT (slopes A B) Z)).eqTrans
      ((affine_at _ _ _).eqTrans (lift.eqTrans (outside_at B Z i).eqSymm))
    simpa only [Δ, x, S, A, B, Z, i, Syn.shift, subst_length, subst_pairT, subst_slopes] using read
  exact (product_split affineBody (length R) (length U) x).eqTrans (qmul_congr left right)

def centerBody : PTm 2 := qsub qzero (entry (fstT (var 1)) (var 0))

theorem center_at (U z i : PTm n) : Γ ⊢[PRAAx]
    inst2 centerBody i (pairT U z) ≐ qsub qzero (entry U i) := by
  simp only [inst2, centerBody, subst_qsub, subst_qzero, subst_entry, subst_fstT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact qsub_congr (.eqRefl _) (entry_congr (fst_pair U z) (.eqRefl _))

/-- Extract the center constant from each actual outside linear factor. -/
theorem outside_linear_product (U z : PTm n) (hU : Γ ⊢[PRAAx] outsideRoots U)
    (hc : Γ ⊢[PRAAx] canonicalCoefficients U) : Γ ⊢[PRAAx]
    linearProduct U (length U) (chartPoint z) ≐
      qmul (linearProduct U (length U) qzero) (outsideProduct U z) := by
  let x := pairT U z
  have factored : Γ ⊢[PRAAx] qprod linearBody (length U) (pairT U (chartPoint z)) ≐
      qprod (multiplyBody centerBody outsideBody) (length U) x := by
    refine product_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    let A := Syn.shift U
    let Z := Syn.shift z
    let i : PTm (n+1) := var 0
    let Δ := lt i (Syn.shift (length U)) :: Γ.map Fm.shift
    have slot : Δ ⊢[PRAAx] lt i (length A) := by
      simpa only [Δ, A, Syn.shift, subst_length] using (Prf.hyp0 : Δ ⊢[PRAAx] _)
    have outside : Δ ⊢[PRAAx] outsideCut (entry A i) := hU.allOpen.wk.impE slot
    have canon : Δ ⊢[PRAAx] canonical (entry A i) := hc.allOpen.wk.impE slot
    have center : Δ ⊢[PRAAx] inst2 centerBody i (pairT A Z) ≐ qnegative (entry A i) :=
      (center_at A Z i).eqTrans (qzero_add _ (qnegative_canonical _))
    have main : Δ ⊢[PRAAx] inst2 linearBody i (pairT A (chartPoint Z)) ≐
        inst2 (multiplyBody centerBody outsideBody) i (pairT A Z) := by
      rw [multiply_body_at]
      exact (linear_at A (chartPoint Z) i).eqTrans
        ((outside_affine (entry A i) Z canon outside).eqSymm.eqTrans
          (qmul_congr center.eqSymm (outside_at A Z i).eqSymm))
    simpa only [Δ, x, A, Z, i, Syn.shift, subst_pairT, subst_chartPoint'] using main
  have center : Γ ⊢[PRAAx] qprod centerBody (length U) x ≐ linearProduct U (length U) qzero := by
    refine product_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    let A := Syn.shift U
    let Z := Syn.shift z
    let i : PTm (n+1) := var 0
    let Δ := lt i (Syn.shift (length U)) :: Γ.map Fm.shift
    simpa only [Δ, x, A, Z, i, Syn.shift, subst_pairT, subst_qzero] using
      (center_at (Γ := Δ) A Z i).eqTrans (linear_at A qzero i).eqSymm
  exact factored.eqTrans ((product_multiply _ _ _ _).eqTrans (qmul_congr center (.eqRefl _)))

private theorem denominator_center (R N : PTm n) :
    Γ ⊢[PRAAx] denominatorProduct R N qzero ≐ qone := by
  have all : Γ ⊢[PRAAx] .all (denominatorProduct (Syn.shift R) (var 0) qzero ≐ qone) := by
    ipra_qfind [CountedDiskBlaschkeFactorization.subst_denominatorProduct, subst_qzero, subst_qone]
    · exact GaussianRationalFiniteProduct.product_zero denominatorBody (pairT R qzero)
    · have row : ((denominatorProduct (Syn.shift R) (var 0) qzero ≐ qone) :: Γ.map Fm.shift) ⊢[PRAAx]
          denominator (entry (Syn.shift R) (var 0)) qzero ≐ qone :=
        (qsub_congr (.eqRefl _) (qmul_zero_right _)).eqTrans
          (GaussianRationalReconstruction.qsub_zero_right qone qone_canonical)
      exact (GaussianRationalFiniteProduct.product_succ denominatorBody (var 0) (pairT (Syn.shift R) qzero)).eqTrans
        ((qmul_congr Prf.hyp0 ((denominator_at (Syn.shift R) qzero (var 0)).eqTrans row)).eqTrans
          (qmul_one_right qone qone_canonical))
  simpa only [Fm.subst_eq, CountedDiskBlaschkeFactorization.subst_denominatorProduct, subst_qzero, subst_qone,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using all.allE N

/-- When the outside polynomial reads as its lead times the actual
outside root product, the remainder at the radial query is its center
value times the affine product used in the Mercator sum. -/
theorem remainder_normalized (C R U d lead z : PTm n)
    (hc : Γ ⊢[PRAAx] length C ≐ succ d)
    (hU : Γ ⊢[PRAAx] outsideRoots U) (hu : Γ ⊢[PRAAx] canonicalCoefficients U)
    (hz : Γ ⊢[PRAAx] evaluate C (chartPoint z) ≐ qmul lead (linearProduct U (length U) (chartPoint z)))
    (h0 : Γ ⊢[PRAAx] evaluate C qzero ≐ qmul lead (linearProduct U (length U) qzero)) :
    Γ ⊢[PRAAx] evaluate (remainderBuffer C R d (length R)) (chartPoint z) ≐
      qmul (evaluate (remainderBuffer C R d (length R)) qzero) (affineProduct R U z) := by
  let Q := remainderBuffer C R d (length R)
  let P := linearProduct U (length U) qzero
  let F := outsideProduct U z
  let G := denominatorProduct R (length R) (chartPoint z)
  have read (v : PTm n) : Γ ⊢[PRAAx] evaluate Q v ≐ qmul (evaluate C v) (denominatorProduct R (length R) v) := by
    have row := denominator_buffer (Γ := Γ) R (length R) v
    exact (GaussianRationalPolynomialProduct.product_evaluation _ _ _ _ _ hc row.andE₁).eqTrans
      (qmul_congr (.eqRefl _) row.andE₂)
  have origin : Γ ⊢[PRAAx] evaluate Q qzero ≐ qmul lead P :=
    (read qzero).eqTrans ((qmul_congr h0 (denominator_center R (length R))).eqTrans
      (qmul_one_right _ (GaussianRationalHorner.qmul_canonical _ _)))
  have normalized : Γ ⊢[PRAAx] evaluate C (chartPoint z) ≐ qmul (qmul lead P) F :=
    hz.eqTrans ((qmul_congr (.eqRefl _) (outside_linear_product U z hU hu)).eqTrans
      (qmul_associative lead P F).eqSymm)
  exact (read (chartPoint z)).eqTrans ((qmul_congr normalized (.eqRefl G)).eqTrans
    ((qmul_associative (qmul lead P) F G).eqTrans
      (qmul_congr origin.eqSymm ((qmul_commutative F G).eqTrans (product_by_root_lists R U z).eqSymm))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskMercatorNormalization
