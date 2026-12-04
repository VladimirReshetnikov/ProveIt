import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedRectangleRootSelection
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalContourKernelReading
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedRealKernelPrecision
import IPRADerivations.Analysis.Integration.RiemannSums.GaussianRationalRiemannRefinement

/-! # Direct kernel sampling at each retained residue occurrence -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRectangleResidueSampling

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open StandardArithmetic (eval_add eval_mul eval_monus eval_two holds_le)
open StandardGaussian (readGaussian readGaussian_represented readInteger readGaussian_congr)
open StandardGaussianFiniteFolds (read_qzero read_sum read_eq_of_value_eq)
open RetainedRectangleRootSelection (physicalRoot crossingBit subst_crossingBit crossing_bit_cases
  crossingCount sum_crossed_eq_masked read_crossing_count meshDenominator leftNumerator heightNumerator
  read_selected_mesh crossing_bit_iff crossingSyntax crossing_bit_scale)
open OneSidedRectangleResidues (crossed)
open OneSidedRectangleIntegral (region)
open OneSidedHorizontalError (smoothingKernel)
open RetainedHorizontalContourKernel (kernel)
open RetainedHorizontalContourKernelReading (horizontalPoint kernel_error_of_real_lower)
open ComplexQuarticTableReading (imaginaryArgument)
open ComplexLogarithmRemainder (re im)
open GaussianRationalL1 (rawGaussian rawDen raw_represents raw_den_positive)
open GaussianRationalHorner (qzero)
open GaussianRationalFiniteSum (sum)
open RationalArithmetic (select subst_select)
open QuarticTaylorCoefficientReading (eval_anchor)
open GeneratedExponentTables (block)
open NonprincipalExponentTaylorSplit (roots)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalRiemannRefinement (termsDistance sum_distance)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open RetainedRealKernelPrecision (precisionNumerator kernel_later subst_precisionNumerator)
open scoped BigOperators Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def positiveRealNumerator (J r : PTm n) : PTm n :=
  (re (rawGaussian r)).pos+QuarticTaylorCoefficientProgram.anchor J*rawDen r

private def realNumerator (J r : PTm n) : PTm n :=
  monus (positiveRealNumerator J r) (re (rawGaussian r)).neg

/-- Translate the returned root to the report coordinates before running
the original signed Gaussian rational kernel sampler. -/
def rootKernel (p y h J r : PTm n) : PTm n :=
  let v := im (rawGaussian r)
  kernel p y h (realNumerator J r) (rawDen r) v.pos v.neg

ipra_subst positiveRealNumerator [ComplexLogarithmRemainder.re,GaussianRationalL1.subst_rawGaussian,
  GaussianRationalL1.subst_rawDen,QuarticTaylorCoefficientProgram.subst_anchor]
ipra_subst realNumerator [ComplexLogarithmRemainder.re,GaussianRationalL1.subst_rawGaussian]
ipra_subst rootKernel [ComplexLogarithmRemainder.im,GaussianRationalL1.subst_rawGaussian,
  GaussianRationalL1.subst_rawDen]

private theorem rawDen_pos (r : PTm n) (e : Fin n → ℕ) : 0 < termValue (rawDen r) e :=
  (holds_le _ _ e).1 (naturalTerms_sound (raw_den_positive (Γ := []) r) e (by simp))

private theorem read_kernel_point (J r : PTm n) (e : Fin n → ℕ) (h : 0 ≤ (physicalRoot r J e).re) :
    let v := im (rawGaussian r)
    horizontalPoint (termValue (realNumerator J r) e) (termValue (rawDen r) e)
      (termValue v.pos e) (termValue v.neg e) = physicalRoot r J e := by
  let D := rawDen r
  let w := rawGaussian r
  let a := positiveRealNumerator J r
  let b := (re w).neg
  have hp : 0 < termValue D e := rawDen_pos r e
  have hd : (0 : ℝ) < termValue D e := by exact_mod_cast hp
  have read := readGaussian_represented r w D e (raw_represents r) hp
  have rx : (physicalRoot r J e).re = ((termValue a e : ℝ)-termValue b e)/termValue D e := by
    have hr := congrArg Complex.re read
    simp only [readInteger,w] at hr
    simp only [physicalRoot,Complex.add_re,Complex.natCast_re,a,b,positiveRealNumerator,eval_add,eval_mul,
      eval_anchor,Nat.cast_add,Nat.cast_mul]
    rw [hr]
    field_simp [hd.ne']
    ring
  have le_ba : termValue b e ≤ termValue a e := by
    rw [rx] at h
    have hnum : (0 : ℝ) ≤ (termValue a e : ℝ)-termValue b e := by simpa using (le_div_iff₀ hd).1 h
    exact_mod_cast sub_nonneg.1 hnum
  apply Complex.ext
  · change (termValue (realNumerator J r) e : ℝ)/termValue D e = (physicalRoot r J e).re
    rw [realNumerator,eval_monus,Nat.cast_sub le_ba,rx]
  · simpa only [horizontalPoint,physicalRoot,Complex.add_im,Complex.natCast_im,_root_.add_zero,
      imaginaryArgument,readInteger,w] using (congrArg Complex.im read).symm

/-- The exact sampler covers every crossed root, including real roots.
No approximation of the input coordinates is used. -/
theorem root_kernel_error (p y h J r : PTm n) (e : Fin n → ℕ)
    (hy : 0 < termValue y e) (hh : 0 < termValue h e)
    (hlo : (1 : ℝ)/4 ≤ (physicalRoot r J e).re) (hhi : (physicalRoot r J e).re ≤ 2) :
    let Y := termValue y e+termValue h e
    ‖smoothingKernel (termValue y e) Y (termValue h e) (physicalRoot r J e)-
      readGaussian (rootKernel p y h J r) e‖ ≤
      8*((Y : ℝ)^3+(termValue y e : ℝ)^3)/((termValue h e : ℝ)*(2 : ℝ)^(termValue p e)) := by
  let v := im (rawGaussian r)
  let S := rawDen r
  let x := realNumerator J r
  have hS := rawDen_pos r e
  have hSr : (0 : ℝ) < termValue S e := by exact_mod_cast hS
  have reading := read_kernel_point J r e ((by norm_num : (0 : ℝ) ≤ 1/4).trans hlo)
  dsimp only at reading
  have reEq : (termValue x e : ℝ)/termValue S e = (physicalRoot r J e).re := congrArg Complex.re reading
  have hi : termValue x e ≤ 2*termValue S e := by
    have h := (div_le_iff₀ hSr).1 (reEq.trans_le hhi)
    exact_mod_cast h
  have err := kernel_error_of_real_lower p y h x S v.pos v.neg e hy hh hS hi (reEq.symm ▸ hlo)
  simpa only [x,S,v,reading,rootKernel] using err

/-- An unselected row contributes the canonical Gaussian zero. -/
def residueRow (p y h J S L U r : PTm n) : PTm n :=
  select (crossingBit J S L U r) qzero (rootKernel p y h J r)

ipra_subst residueRow [qzero]

/-- The object fold row retains the original sample when its crossing bit is one. -/
theorem residue_row_selected (p y h J S L U r : PTm n)
    (hit : Γ ⊢[PRAAx] crossingBit J S L U r ≐ one) :
    Γ ⊢[PRAAx] residueRow p y h J S L U r ≐ rootKernel p y h J r :=
  RationalArithmetic.select_one _ _ _ hit

/-- The object fold row contributes zero when its crossing bit is zero. -/
theorem residue_row_rejected (p y h J S L U r : PTm n)
    (miss : Γ ⊢[PRAAx] crossingBit J S L U r ≐ zero) :
    Γ ⊢[PRAAx] residueRow p y h J S L U r ≐ qzero :=
  RationalArithmetic.select_zero _ _ _ miss

def foldData (p y h J S L U R : PTm n) : PTm n :=
  pairT (pairT p y) (pairT (pairT h J) (pairT (pairT S L) (pairT U R)))

def foldBody : PTm 2 :=
  let d := var 1
  let py := fstT d
  let hj := fstT (sndT d)
  let sl := fstT (sndT (sndT d))
  let ur := sndT (sndT (sndT d))
  residueRow (fstT py) (sndT py) (fstT hj) (sndT hj) (fstT sl) (sndT sl) (fstT ur)
    (entry (sndT ur) (var 0))

/-- The finite Gaussian sum of the original kernel samples selected by
the exact crossing bit. -/
def residueFold (p y h J S L U R : PTm n) : PTm n := sum foldBody (length R) (foldData p y h J S L U R)

theorem fold_body_at (p y h J S L U R i : PTm n) :
    Γ ⊢[PRAAx] inst2 foldBody i (foldData p y h J S L U R) ≐
      residueRow p y h J S L U (entry R i) := by
  simp only [foldBody,inst2,subst_residueRow,subst_fstT,subst_sndT,subst_entry,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  have py := fst_pair (Γ := Γ) (pairT p y) (pairT (pairT h J) (pairT (pairT S L) (pairT U R)))
  have rest := snd_pair (Γ := Γ) (pairT p y) (pairT (pairT h J) (pairT (pairT S L) (pairT U R)))
  have hj := rest.fstE
  have sl := rest.sndE.fstE
  have ur := rest.sndE.sndE
  ipra_congr (residueRow (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6)
      (entry (var 7) (var 8)) : PTm 9)
    with [py.fstE,py.sndE,hj.fstE,hj.sndE,sl.fstE,sl.sndE,ur.fstE,ur.sndE,.eqRefl i]
    using [foldData]

ipra_subst foldData

/-- A selected root lies to the right of the actual cleared abscissa,
so its report kernel is evaluated at real coordinate at least one quarter. -/
private theorem root_real_lower (J S L U r : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hL : Γ ⊢[PRAAx] le S (num 4*L))
    (hit : Γ ⊢[PRAAx] crossingBit J S L U r ≐ one) :
    Γ ⊢[PRAAx] le (rawDen r) (num 4*realNumerator J r) := by
  let D := rawDen r
  let a := positiveRealNumerator J r
  let b := (re (rawGaussian r)).neg
  let x := realNumerator J r
  have hit' := Prf.impE (crossing_bit_iff (Γ := Γ) J S L U r).andE₁ hit
  have ordered : Γ ⊢[PRAAx] le (L*D+S*b) (S*a) := hit'.andE₁
  have hcancel {v w : PTm n} (p : Γ ⊢[PRAAx] le (S*v) (S*w)) : Γ ⊢[PRAAx] le v w :=
    mul_le_cancel_at (Common.pos_of_one_le hS) p
  have hba : Γ ⊢[PRAAx] le b a := hcancel (le_trans (le_add_left _ _) ordered)
  have hx : Γ ⊢[PRAAx] b+x ≐ a := (eq_add_of_le hba).eqSymm
  have cle : Γ ⊢[PRAAx] le (L*D) (S*x) := by
    apply le_of_add_le_add_right (c := S*b)
    exact le_congr (.eqRefl _) ((congrMul (.eqRefl S) hx.eqSymm).eqTrans (by ipra_ring)) ordered
  apply hcancel
  exact le_congr (by ipra_ring) (by ipra_ring)
    (le_trans (mul_le_mul_right D hL) (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left (num 4) cle)))

private theorem residue_row_later (p t y h J S L U r : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hS : Γ ⊢[PRAAx] le one S) (hL : Γ ⊢[PRAAx] le S (num 4*L))
    (hpt : Γ ⊢[PRAAx] le p t) :
    Γ ⊢[PRAAx] distanceBounded (residueRow t y h J S L U r)
      (residueRow p y h J S L U r) (precisionNumerator y h) (unit p) := by
  refine .orE (crossing_bit_cases J S L U r) ?_ ?_
  · have miss : (crossingBit J S L U r ≐ zero) :: Γ ⊢[PRAAx] crossingBit J S L U r ≐ zero := .hyp0
    have dz := distance_refl_zero qzero (unit p) (unit_positive (Γ := (crossingBit J S L U r ≐ zero) :: Γ) p)
    have d := GaussianRationalDistanceOrder.distance_radius_mono qzero qzero zero (unit p)
      (precisionNumerator y h) (unit p) (unit_positive p) (unit_positive p)
      (le_congr (zero_mul (unit p)).eqSymm (.eqRefl _) (zero_le _)) dz
    exact distance_congr (residue_row_rejected t y h J S L U r miss).eqSymm
      (residue_row_rejected p y h J S L U r miss).eqSymm (.eqRefl _) (.eqRefl _) d
  · have hit : (crossingBit J S L U r ≐ one) :: Γ ⊢[PRAAx] crossingBit J S L U r ≐ one := .hyp0
    have d := kernel_later p t y h (realNumerator J r) (rawDen r)
      (im (rawGaussian r)).pos (im (rawGaussian r)).neg
      hy.wk hh.wk (raw_den_positive r) (root_real_lower J S L U r hS.wk hL.wk hit) hpt.wk
    exact distance_congr (residue_row_selected t y h J S L U r hit).eqSymm
      (residue_row_selected p y h J S L U r hit).eqSymm (.eqRefl _) (.eqRefl _) d

/-- Retiming the original crossed-root fold charges one exact row budget
for each occurrence in the returned root table. -/
theorem residue_fold_later (p t y h J S L U R : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hS : Γ ⊢[PRAAx] le one S) (hL : Γ ⊢[PRAAx] le S (num 4*L))
    (hpt : Γ ⊢[PRAAx] le p t) :
    Γ ⊢[PRAAx] distanceBounded (residueFold t y h J S L U R) (residueFold p y h J S L U R)
      (length R*precisionNumerator y h) (unit p) := by
  refine sum_distance foldBody foldBody (length R) (foldData t y h J S L U R)
    (foldData p y h J S L U R) _ _ (unit_positive p) (.allI (.impI ?_))
  let s (z : PTm n) := Syn.shift z
  let i : PTm (n+1) := var 0
  let Δ := lt i (length (s R)) :: Γ.map Fm.shift
  have hL' : Δ ⊢[PRAAx] le (s S) (num 4*s L) := by
    simpa only [Δ,s,Fm.shift,Syn.shift,subst_le,PTm.subst_mul,PTm.subst_num] using hL.shift.wk
  have d := residue_row_later (Γ := Δ) (s p) (s t) (s y) (s h) (s J) (s S) (s L) (s U) (entry (s R) i)
    (Order.shift_one_le hy).wk (Order.shift_one_le hh).wk (Order.shift_one_le hS).wk hL' (Order.shift_le hpt).wk
  have e (v : PTm n) := fold_body_at (Γ := Δ) (s v) (s y) (s h) (s J) (s S) (s L) (s U) (s R) i
  simpa only [termsDistance,s,i,Δ,Syn.shift,subst_foldData,subst_precisionNumerator,subst_unit,
    LeanProofs.IPRA.Foundations.SequenceComposition.subst_length] using
    distance_congr (e t).eqSymm (e p).eqSymm (.eqRefl _) (.eqRefl _) d

/-- Refinement preserves the literal residue sum at the same phase
clock, including repeated occurrences and every rejected root. -/
theorem residue_fold_scale (p y h J S L U R K : PTm n) (hK : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] residueFold p y h J (K*S) (K*L) (K*U) R ≐ residueFold p y h J S L U R := by
  refine GaussianRationalFiniteSum.sum_congr_bounded foldBody foldBody (length R)
    (foldData p y h J (K*S) (K*L) (K*U) R) (foldData p y h J S L U R) (.allI (.impI ?_))
  let s (z : PTm n) := Syn.shift z
  let i : PTm (n+1) := var 0
  let Δ := lt i (length (s R)) :: Γ.map Fm.shift
  let z := entry (s R) i
  have bit := crossing_bit_scale (Γ := Δ) (s J) (s S) (s L) (s U) z (s K) (Order.shift_one_le hK).wk
  have row : Δ ⊢[PRAAx]
      residueRow (s p) (s y) (s h) (s J) (s K*s S) (s K*s L) (s K*s U) z ≐
        residueRow (s p) (s y) (s h) (s J) (s S) (s L) (s U) z := by
    let v := rootKernel (s p) (s y) (s h) (s J) z
    have e : Δ ⊢[PRAAx] select (crossingBit (s J) (s K*s S) (s K*s L) (s K*s U) z) qzero v ≐
        select (crossingBit (s J) (s S) (s L) (s U) z) qzero v := by
      ipra_congr (select (var 0) (var 1) (var 2) : PTm 3) with [bit,.eqRefl qzero,.eqRefl v]
    exact e
  have f := fold_body_at (Γ := Δ) (s p) (s y) (s h) (s J) (s K*s S) (s K*s L) (s K*s U) (s R) i
  have c := fold_body_at (Γ := Δ) (s p) (s y) (s h) (s J) (s S) (s L) (s U) (s R) i
  simpa only [s,i,Δ,Syn.shift,PTm.subst_mul,subst_foldData,LeanProofs.IPRA.Foundations.SequenceComposition.subst_length]
    using f.eqTrans (row.eqTrans c.eqSymm)

private theorem read_mask (b v : PTm n) (e : Fin n → ℕ)
    (hb : termValue b e = 0 ∨ termValue b e = 1) :
    readGaussian (select b qzero v) e =
      if termValue b e = 1 then readGaussian v e else 0 := by
  have hOne : termValue (one : PTm n) e = 1 := rfl
  rcases hb with h₀ | h₁
  · have reading : readGaussian (select b qzero v) e = readGaussian (qzero : PTm n) e := by
      apply read_eq_of_value_eq e
      simp only [select,eval_add,eval_mul,eval_monus,hOne,h₀,Nat.zero_mul,Nat.sub_zero,Nat.one_mul,Nat.zero_add]
    simp only [h₀,reading,read_qzero,zero_ne_one,if_false]
  · have reading : readGaussian (select b qzero v) e = readGaussian v e := by
      apply read_eq_of_value_eq e
      simp only [select,eval_add,eval_mul,eval_monus,hOne,h₁,Nat.one_mul,Nat.sub_self,Nat.zero_mul,Nat.add_zero]
    simp only [h₁,reading,if_true]

private theorem read_row (p y h J S L U r : PTm n) (e : Fin n → ℕ) :
    readGaussian (residueRow p y h J S L U r) e =
      if termValue (crossingBit J S L U r) e = 1 then readGaussian (rootKernel p y h J r) e else 0 :=
  read_mask (crossingBit J S L U r) (rootKernel p y h J r) e
    (naturalTerms_sound (crossing_bit_cases (Γ := []) J S L U r) e (by simp))

/-- The actual Gaussian fold reads as one kernel sample per crossed occurrence. -/
theorem read_residue_fold (p y h J S L U R : PTm n) (e : Fin n → ℕ) (hS : 0 < termValue S e) :
    readGaussian (residueFold p y h J S L U R) e =
      ∑ i ∈ crossed (Finset.range (termValue (length R) e)) (fun j => physicalRoot (entry R (num j)) J e)
        ((termValue L e : ℝ)/termValue S e) 2 (-(termValue U e : ℝ)/termValue S e)
        ((termValue U e : ℝ)/termValue S e), readGaussian (rootKernel p y h J (entry R (num i))) e := by
  rw [residueFold,read_sum,sum_crossed_eq_masked J S L U R e hS]
  exact Finset.sum_congr rfl fun i _ =>
    (readGaussian_congr e (fold_body_at p y h J S L U R (num i))).trans (read_row p y h J S L U _ e)

/-- The full error uses the actual computed crossing count and gives
one dyadic kernel error per occurrence, with multiplicity. -/
theorem residue_fold_error (p y h J S L U R : PTm n) (e : Fin n → ℕ)
    (hy : 0 < termValue y e) (hh : 0 < termValue h e) (hS : 0 < termValue S e)
    (hL : (1 : ℝ)/4 ≤ (termValue L e : ℝ)/termValue S e) :
    let Y := termValue y e+termValue h e
    let α := fun i => physicalRoot (entry R (num i)) J e
    let C := crossed (Finset.range (termValue (length R) e)) α
      ((termValue L e : ℝ)/termValue S e) 2 (-(termValue U e : ℝ)/termValue S e) ((termValue U e : ℝ)/termValue S e)
    ‖(∑ i ∈ C, smoothingKernel (termValue y e) Y (termValue h e) (α i))-
      readGaussian (residueFold p y h J S L U R) e‖ ≤
      (termValue (crossingCount J S L U R) e : ℝ)*
        (8*((Y : ℝ)^3+(termValue y e : ℝ)^3)/((termValue h e : ℝ)*(2 : ℝ)^(termValue p e))) := by
  classical
  dsimp only
  rw [read_crossing_count J S L U R e hS,read_residue_fold p y h J S L U R e hS]
  rw [← Finset.sum_sub_distrib]
  let Y := termValue y e+termValue h e
  let C := crossed (Finset.range (termValue (length R) e)) (fun i => physicalRoot (entry R (num i)) J e)
    ((termValue L e : ℝ)/termValue S e) 2 (-(termValue U e : ℝ)/termValue S e) ((termValue U e : ℝ)/termValue S e)
  let E := 8*((Y : ℝ)^3+(termValue y e : ℝ)^3)/((termValue h e : ℝ)*(2 : ℝ)^(termValue p e))
  let error := fun i => smoothingKernel (termValue y e) Y (termValue h e) (physicalRoot (entry R (num i)) J e)-
    readGaussian (rootKernel p y h J (entry R (num i))) e
  change ‖∑ i ∈ C, error i‖ ≤ (C.card : ℝ)*E
  calc
    _ ≤ ∑ i ∈ C, ‖error i‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ C, E := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hm := (Finset.mem_filter.1 hi).2
      have re_bounds : (termValue L e : ℝ)/termValue S e ≤ (physicalRoot (entry R (num i)) J e).re ∧
          (physicalRoot (entry R (num i)) J e).re ≤ 2 := hm.1
      exact root_kernel_error p y h J (entry R (num i)) e hy hh (hL.trans re_bounds.1) re_bounds.2
    _ = _ := by simp

/-- The same estimate for the literal generated packet and scheduled split. -/
theorem retained_residue_fold_error (p y h q ordinal J k S L U : PTm n) (e : Fin n → ℕ)
    (hy : 0 < termValue y e) (hh : 0 < termValue h e) (hS : 0 < termValue S e)
    (hL : (1 : ℝ)/4 ≤ (termValue L e : ℝ)/termValue S e) :
    let T := entry (block q) ordinal
    let R := roots (sndT T) q (fstT T) J k
    let Y := termValue y e+termValue h e
    let α := fun i => physicalRoot (entry R (num i)) J e
    let C := crossed (Finset.range (termValue (length R) e)) α
      ((termValue L e : ℝ)/termValue S e) 2 (-(termValue U e : ℝ)/termValue S e) ((termValue U e : ℝ)/termValue S e)
    ‖(∑ i ∈ C, smoothingKernel (termValue y e) Y (termValue h e) (α i))-
      readGaussian (residueFold p y h J S L U R) e‖ ≤
      (termValue (crossingCount J S L U R) e : ℝ)*
        (8*((Y : ℝ)^3+(termValue y e : ℝ)^3)/((termValue h e : ℝ)*(2 : ℝ)^(termValue p e))) :=
  residue_fold_error p y h J S L U _ e hy hh hS hL

/-- The exact residue fold at the report's original selected mesh indices.
The left mesh itself supplies the real-part guard in the kernel estimate. -/
theorem selected_residue_fold_error (p y h q ordinal J k N M a b : PTm n) (e : Fin n → ℕ)
    (hy : 0 < termValue y e) (hh : 0 < termValue h e)
    (hN : 0 < termValue N e) (hM : 0 < termValue M e) :
    let T := entry (block q) ordinal
    let R := roots (sndT T) q (fstT T) J k
    let Y := termValue y e+termValue h e
    let c := OneSidedLeftMesh.abscissa (termValue N e) (termValue a e)
    let H := OneSidedHorizontalMesh.height (termValue J e) (termValue M e) (termValue b e)
    let S := meshDenominator N M
    let L := leftNumerator N M a
    let U := heightNumerator J N M b
    let α := fun i => physicalRoot (entry R (num i)) J e
    let C := crossed (Finset.range (termValue (length R) e)) α c 2 (-H) H
    ‖(∑ i ∈ C, smoothingKernel (termValue y e) Y (termValue h e) (α i))-
      readGaussian (residueFold p y h J S L U R) e‖ ≤
      (termValue (crossingCount J S L U R) e : ℝ)*
        (8*((Y : ℝ)^3+(termValue y e : ℝ)^3)/((termValue h e : ℝ)*(2 : ℝ)^(termValue p e))) := by
  obtain ⟨hS,left,height⟩ := read_selected_mesh J N M a b e hN hM
  have hL : (1 : ℝ)/4 ≤ (termValue (leftNumerator N M a) e : ℝ)/termValue (meshDenominator N M) e := by
    rw [left,OneSidedLeftMesh.abscissa]
    exact le_add_of_nonneg_right (by positivity)
  have err := retained_residue_fold_error p y h q ordinal J k (meshDenominator N M)
    (leftNumerator N M a) (heightNumerator J N M b) e hy hh hS hL
  simpa only [neg_div,left,height] using err

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRectangleResidueSampling
