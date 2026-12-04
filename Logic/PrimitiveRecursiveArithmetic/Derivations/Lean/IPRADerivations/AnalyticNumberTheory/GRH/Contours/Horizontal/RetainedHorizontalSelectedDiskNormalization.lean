import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalSelectedDiskAffineProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalSelectedDiskLogTable
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.GaussianRationalProductAlgebra
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianRationalInvertibleNorm

/-! Finite product normalization for the selected horizontal disk. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalSelectedDiskNormalization

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianRationalHorner (canonical qadd qmul qzero qmul_canonical subst_qadd subst_qmul subst_qzero)
open GaussianRationalMetric (qnormSq subst_qnormSq)
open GaussianRationalSyntheticDivision (qone qmul_congr qzero_add subst_qone)
open GaussianRationalProductWitness (qnormSq_congr norm_multiply)
open GaussianRationalInvertibleNorm (norm_nonnegative)
open GaussianRationalFiniteProduct (qprod subst_qprod product_zero product_succ product_congr_bounded)
open GaussianRationalProductAlgebra (multiplyBody multiply_body_at product_multiply)
open GaussianEuclideanDistanceName (fraction subst_fraction)
open RationalArgmin (rationalLE rationalLE_congr subst_rationalLE)
open RetainedRadiusMark (radiusMark)
open RetainedHorizontalSelectedDiskSlopes (affine displacement)
open RetainedHorizontalSelectedDiskAffineProduct (centerFactor center_norm_le boundary_norm)
open RetainedHorizontalSelectedDiskLogTable (slopes slope_at subst_slopes affineProduct)
open CountedDiskMercatorNormalization (affineBody affine_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem norm_mul_le (a b A B : PTm n)
    (ha : Γ ⊢[PRAAx] rationalLE (qnormSq a) (qnormSq A))
    (hb : Γ ⊢[PRAAx] rationalLE (qnormSq b) (qnormSq B)) :
    Γ ⊢[PRAAx] rationalLE (qnormSq (qmul a b)) (qnormSq (qmul A B)) :=
  rationalLE_congr (norm_multiply a b).eqSymm (norm_multiply A B).eqSymm
    (RationalAlgebra.multiply_monotone₂ _ _ _ _ (norm_nonnegative b) (norm_nonnegative A) ha hb)

private theorem norm_product_le (f g : PTm 2) (N x y : PTm n)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      rationalLE (qnormSq (inst2 f (var 0) (Syn.shift x))) (qnormSq (inst2 g (var 0) (Syn.shift y))))) :
    Γ ⊢[PRAAx] rationalLE (qnormSq (qprod f N x)) (qnormSq (qprod g N y)) := by
  let E : Fm PTm (n+1) := rationalLE (qnormSq (qprod f (var 0) (Syn.shift x)))
    (qnormSq (qprod g (var 0) (Syn.shift y)))
  have step : Γ ⊢[PRAAx] E.subst (Syn.inst N) := by
    refine qfIndUpTo N trivial ?_ ?_
    · simp only [E,subst_rationalLE,subst_qnormSq,subst_qprod,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
      exact rationalLE_congr (qnormSq_congr (product_zero f x).eqSymm)
        (qnormSq_congr (product_zero g y).eqSymm) (RationalArgmin.reflexive (qnormSq qone))
    · simp only [E,subst_rationalLE,subst_qnormSq,subst_qprod,Syn.subst_var,Syn.repl_zero,subst_repl_shift]
      refine .impI ?_
      exact rationalLE_congr (qnormSq_congr (product_succ f (var 0) (Syn.shift x)).eqSymm)
        (qnormSq_congr (product_succ g (var 0) (Syn.shift y)).eqSymm)
        (norm_mul_le _ _ _ _ Prf.hyp1 (.impE h.allOpen.wk.wk Prf.hyp0))
  simpa only [E,subst_rationalLE,subst_qnormSq,subst_qprod,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using step

private theorem subst_radiusMark {m : ℕ} (σ : Fin n → PTm m) (J R : PTm n) (top : Bool) :
    Syn.subst σ (radiusMark J R top) = radiusMark (Syn.subst σ J) (Syn.subst σ R) top := by
  simp [radiusMark, Search.mu]

private theorem subst_displacement {m : ℕ} (σ : Fin n → PTm m) (J R a r : PTm n) (top : Bool) :
    Syn.subst σ (displacement J R a r top) =
      displacement (Syn.subst σ J) (Syn.subst σ R) (Syn.subst σ a) (Syn.subst σ r) top := by
  simp [displacement, GaussianDominantPairAlgebra.radiusPoint, GaussianDominantPairAlgebra.radiusNumerator]

private theorem subst_centerFactor {m : ℕ} (σ : Fin n → PTm m) (J R a r : PTm n) (top : Bool) :
    Syn.subst σ (centerFactor J R a r top) =
      centerFactor (Syn.subst σ J) (Syn.subst σ R) (Syn.subst σ a) (Syn.subst σ r) top := by
  simp [centerFactor, subst_displacement]

def data (J R ξ : PTm n) (top : Bool) : PTm n := pairT (pairT J R) (pairT (slopes J R top) ξ)
ipra_subst data

private def baseJ (x : PTm n) : PTm n := fstT (fstT x)
private def baseR (x : PTm n) : PTm n := sndT (fstT x)

def linearBody (top : Bool) : PTm 2 :=
  let x := var 1
  let J := baseJ x
  let R := baseR x
  qadd (sndT (sndT x)) (displacement J R (radiusMark J R top) (entry R (var 0)) top)

def centerBody (top : Bool) : PTm 2 :=
  let J := baseJ (var 1)
  let R := baseR (var 1)
  centerFactor J R (radiusMark J R top) (entry R (var 0)) top

def logBody : PTm 2 := inst2 affineBody (var 0) (sndT (var 1))

def normalizedProduct (J R ξ : PTm n) (top : Bool) : PTm n :=
  qprod (linearBody top) (length R) (data J R ξ top)

def centerProduct (J R ξ : PTm n) (top : Bool) : PTm n :=
  qprod (centerBody top) (length R) (data J R ξ top)

theorem linear_at (J R ξ i : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] inst2 (linearBody top) i (data J R ξ top) ≐
      qadd ξ (displacement J R (radiusMark J R top) (entry R i) top) := by
  let A := pairT J R
  let B := pairT (slopes J R top) ξ
  let d := data J R ξ top
  have hJ : Γ ⊢[PRAAx] baseJ d ≐ J := (congrFst (fst_pair A B)).eqTrans (fst_pair J R)
  have hR : Γ ⊢[PRAAx] baseR d ≐ R := (congrSnd (fst_pair A B)).eqTrans (snd_pair J R)
  have hξ : Γ ⊢[PRAAx] sndT (sndT d) ≐ ξ := (congrSnd (snd_pair A B)).eqTrans (snd_pair _ _)
  simp only [linearBody, baseJ, baseR, inst2, subst_qadd, subst_displacement, subst_radiusMark, subst_entry,
    subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (qadd (var 0) (displacement (var 1) (var 2) (radiusMark (var 1) (var 2) top)
    (entry (var 2) (var 3)) top) : PTm 4)
    with [hξ, hJ, hR, .eqRefl i] using [subst_displacement, subst_radiusMark, baseJ, baseR, d]

private theorem center_at (J R ξ i : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] inst2 (centerBody top) i (data J R ξ top) ≐
      centerFactor J R (radiusMark J R top) (entry R i) top := by
  let A := pairT J R
  let B := pairT (slopes J R top) ξ
  let d := data J R ξ top
  have hJ : Γ ⊢[PRAAx] baseJ d ≐ J := (congrFst (fst_pair A B)).eqTrans (fst_pair J R)
  have hR : Γ ⊢[PRAAx] baseR d ≐ R := (congrSnd (fst_pair A B)).eqTrans (snd_pair J R)
  simp only [centerBody, baseJ, baseR, inst2, subst_centerFactor, subst_radiusMark, subst_entry,
    subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (centerFactor (var 0) (var 1) (radiusMark (var 0) (var 1) top) (entry (var 1) (var 2)) top : PTm 3)
    with [hJ, hR, .eqRefl i] using [subst_centerFactor, subst_radiusMark, baseJ, baseR, d]

private theorem log_read (J R ξ i : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] inst2 logBody i (data J R ξ top) ≐ inst2 affineBody i (pairT (slopes J R top) ξ) := by
  let B := pairT (slopes J R top) ξ
  let d := data J R ξ top
  have shape : inst2 logBody i d = inst2 affineBody i (sndT d) := by
    simp [logBody, inst2, Syn.subst_subst]
    congr 1
    funext k
    fin_cases k <;> simp
  rw [shape]
  exact congrInst2 affineBody (.eqRefl i) (snd_pair (pairT J R) B)

private theorem log_product (J R ξ : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] qprod logBody (length R) (data J R ξ top) ≐ affineProduct J R ξ top := by
  refine product_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  let s (t : PTm n) := Syn.shift t
  simpa only [s,Syn.shift,GaussianRationalFiniteSum.termsEqual,subst_data,subst_pairT,subst_slopes] using
    log_read (Γ := lt (var 0) (Syn.shift (length R)) :: Γ.map Fm.shift) (s J) (s R) (s ξ) (var 0) top

/-- The actual affine product, multiplied by its center multiplier,
has squared norm no larger than the exact source root product. -/
theorem boundary_product_norm (J R ξ : PTm n) (top : Bool)
    (hc : Γ ⊢[PRAAx] canonical ξ) (hu : Γ ⊢[PRAAx] qnormSq ξ ≐ fraction one one) :
    Γ ⊢[PRAAx] rationalLE (qnormSq (qmul (centerProduct J R ξ top) (affineProduct J R ξ top)))
      (qnormSq (normalizedProduct J R ξ top)) := by
  let x := data J R ξ top
  let f := centerBody top
  let g := logBody
  let t := linearBody top
  have compare : Γ ⊢[PRAAx] rationalLE (qnormSq (qprod (multiplyBody f g) (length R) x))
      (qnormSq (qprod t (length R) x)) := by
    refine norm_product_le _ _ _ _ _ (.allI (.impI ?_))
    let s (z : PTm n) := Syn.shift z
    let i : PTm (n+1) := var 0
    let Δ := lt i (Syn.shift (length R)) :: Γ.map Fm.shift
    let R' := s R
    let J' := s J
    let ξ' := s ξ
    let y := data J' R' ξ' top
    have hi : Δ ⊢[PRAAx] lt i (length R') := by
      simpa only [Δ,s,R',Syn.shift,subst_length] using (Prf.hyp0 : Δ ⊢[PRAAx] lt i (Syn.shift (length R)))
    have can : Δ ⊢[PRAAx] canonical ξ' := by
      simpa only [ξ',s,Syn.shift,Fm.shift,GaussianRationalHorner.subst_canonical] using hc.shift.wk
    have unit : Δ ⊢[PRAAx] qnormSq ξ' ≐ fraction one one := by
      simpa only [ξ',s,Syn.shift,Fm.shift,Fm.subst_eq,subst_qnormSq,subst_fraction,one,
        ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using hu.shift.wk
    have log : Δ ⊢[PRAAx] inst2 g i y ≐ affine (RetainedHorizontalSelectedDiskSlopes.slope J' R'
        (radiusMark J' R' top) (entry R' i) top) ξ' :=
      (log_read J' R' ξ' i top).eqTrans ((affine_at (slopes J' R' top) ξ' i).eqTrans
        (GaussianRationalSyntheticDivision.qadd_congr (.eqRefl _) (qmul_congr (slope_at J' R' i top hi) (.eqRefl _))))
    have read : Δ ⊢[PRAAx] qnormSq (inst2 (multiplyBody f g) i y) ≐ qnormSq (inst2 t i y) := by
      rw [multiply_body_at]
      exact (qnormSq_congr (qmul_congr (center_at J' R' ξ' i top) log)).eqTrans
        ((boundary_norm J' R' i ξ' top hi can unit).eqSymm.eqTrans (qnormSq_congr (linear_at J' R' ξ' i top)).eqSymm)
    have b := rationalLE_congr (.eqRefl _) read (RationalArgmin.reflexive (qnormSq (inst2 (multiplyBody f g) i y)))
    simpa only [Δ,s,R',J',ξ',i,y,x,Syn.shift,subst_data] using b
  exact rationalLE_congr (qnormSq_congr ((product_multiply f g (length R) x).eqTrans
    (qmul_congr (.eqRefl _) (log_product J R ξ top)))) (.eqRefl _) compare

theorem center_product_independent (J R ξ : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] centerProduct J R ξ top ≐ centerProduct J R qzero top := by
  refine product_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  let s (z : PTm n) := Syn.shift z
  let i : PTm (n+1) := var 0
  let Δ := lt i (Syn.shift (length R)) :: Γ.map Fm.shift
  have e : Δ ⊢[PRAAx] inst2 (centerBody top) i (data (s J) (s R) (s ξ) top) ≐
      inst2 (centerBody top) i (data (s J) (s R) qzero top) :=
    (center_at (s J) (s R) (s ξ) i top).eqTrans (center_at (s J) (s R) qzero i top).eqSymm
  simpa only [Δ,s,i,Syn.shift,GaussianRationalFiniteSum.termsEqual,subst_data,
    subst_qzero] using e

/-- The actual normalized center product is no bigger than the same
multiplier used on the boundary. -/
theorem center_product_norm (J R : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] rationalLE (qnormSq (normalizedProduct J R qzero top))
      (qnormSq (centerProduct J R qzero top)) := by
  refine norm_product_le _ _ _ _ _ (.allI (.impI ?_))
  let s (z : PTm n) := Syn.shift z
  let i : PTm (n+1) := var 0
  let Δ := lt i (Syn.shift (length R)) :: Γ.map Fm.shift
  let R' := s R
  let J' := s J
  let y := data J' R' qzero top
  let v := displacement J' R' (radiusMark J' R' top) (entry R' i) top
  have hi : Δ ⊢[PRAAx] lt i (length R') := by
    simpa only [Δ,s,R',Syn.shift,subst_length] using (Prf.hyp0 : Δ ⊢[PRAAx] lt i (Syn.shift (length R)))
  have e : Δ ⊢[PRAAx] inst2 (linearBody top) i y ≐ v :=
    (linear_at J' R' qzero i top).eqTrans (qzero_add v (qmul_canonical _ _))
  have b := rationalLE_congr (qnormSq_congr e).eqSymm (qnormSq_congr (center_at J' R' qzero i top)).eqSymm
    (center_norm_le J' R' i top hi)
  simpa only [Δ,s,R',J',i,y,Syn.shift,subst_data,subst_qzero] using b

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalSelectedDiskNormalization
