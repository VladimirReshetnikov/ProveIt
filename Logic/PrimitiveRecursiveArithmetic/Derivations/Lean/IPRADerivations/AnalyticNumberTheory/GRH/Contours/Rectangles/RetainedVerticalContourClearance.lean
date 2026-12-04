import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalContourClearance
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedContourFoldPrecision

/-! # Direct real-part clearance for the original centered contour rows -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedVerticalContourClearance

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Probability.Variance (ad)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open ComplexLogarithmRemainder (code re im normSq normSq_eval scale eval_re_code)
open GaussianRootAlgebra (re_sub re_scale)
open GaussianRationalL1 (rawDen rawGaussian raw_den_positive raw_represents)
open GaussianRationalHorner (represents ofGaussian_represents represents_rescale represents_congr positive_product)
open GaussianRationalMetric (qsub qsub_represents)
open GaussianRationalLowerBounds (lower lower_from_representation norm_positive inverse_bound)
open GaussianRationalReciprocal (reciprocal normNumerator)
open RetainedHorizontalContourGeometry (centered subst_centered)
open RetainedHorizontalContourClearance (rootGapDenominator subst_rootGapDenominator rootNormGuard)
open QuarticTaylorCoefficientProgram (anchor)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Cleared distance from the real abscissa to the physical root.  The
input root remains centered at the report anchor. -/
def realGapNumerator (J x S r : PTm n) : PTm n :=
  let g := re (rawGaussian r)
  ad (rawDen r*x+S*g.neg) (rawDen r*(S*anchor J)+S*g.pos)

ipra_subst realGapNumerator [ComplexLogarithmRemainder.re,GaussianRationalL1.subst_rawDen,
  GaussianRationalL1.subst_rawGaussian,QuarticTaylorCoefficientProgram.subst_anchor]

def realGuard (R J x S A B : PTm n) : Fm PTm n :=
  let r := entry (Syn.shift R) (var 0)
  .all (lt (var 0) (length (Syn.shift R)) ⟶
    le (Syn.shift A*rootGapDenominator (Syn.shift S) r)
      (Syn.shift B*realGapNumerator (Syn.shift J) (Syn.shift x) (Syn.shift S) r))

ipra_subst realGuard [Syn.subst_shift,Syn.shift_subst]

theorem real_guard_at (R J x S A B i : PTm n)
    (hg : Γ ⊢[PRAAx] realGuard R J x S A B) (hi : Γ ⊢[PRAAx] lt i (length R)) :
    let r := entry R i
    Γ ⊢[PRAAx] le (A*rootGapDenominator S r) (B*realGapNumerator J x S r) := by
  have rule : Γ ⊢[PRAAx] lt i (length R) ⟶
      le (A*rootGapDenominator S (entry R i)) (B*realGapNumerator J x S (entry R i)) := by
    simpa only [realGuard,Fm.subst_imp,subst_lt,subst_length,subst_le,PTm.subst_mul,
      subst_realGapNumerator,subst_rootGapDenominator,subst_entry,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
      using hg.allE i
  exact Prf.impE rule hi

private theorem real_gap_norm_sq_le (J x S a b r : PTm n) :
    let z := code (⟨x,S*anchor J⟩ : ZT n) (⟨a,b⟩ : ZT n)
    let g := GaussianRootAlgebra.sub (scale (rawDen r) z) (scale S (rawGaussian r))
    let d := realGapNumerator J x S r
    Γ ⊢[PRAAx] le (d*d) (normSq g) := by
  let z := code (⟨x,S*anchor J⟩ : ZT n) (⟨a,b⟩ : ZT n)
  let g := GaussianRootAlgebra.sub (scale (rawDen r) z) (scale S (rawGaussian r))
  let u := rawDen r*x+S*(re (rawGaussian r)).neg
  let v := rawDen r*(S*anchor J)+S*(re (rawGaussian r)).pos
  let d := realGapNumerator J x S r
  let e := ad (im g).pos (im g).neg
  have hreal : ZT.toZ Γ (re g) = ZT.toZ Γ (⟨u,v⟩ : ZT n) := by
    dsimp only [g,z]
    rw [re_sub,re_scale,re_scale,eval_re_code]
    simp only [u,v,ZT.toZ]
    ipra_simps
    ring
  have he := sq_nat (Γ := Γ) (im g)
  have hd := sq_nat (Γ := Γ) (⟨u,v⟩ : ZT n)
  rw [ZT.toZ_sq] at he hd
  have eq : Γ ⊢[PRAAx] normSq g ≐ d*d+e*e := by
    apply deriveNat
    rw [normSq_eval,hreal,he,hd]
    change Groth.ι (Q.mk Γ (d*d))+Groth.ι (Q.mk Γ (e*e)) = _
    rw [Q.mk_add,map_add]
  exact le_congr (.eqRefl _) eq.eqSymm (le_add_right _ _)

/-- Each exact centered row at this abscissa is separated from the
same root by its certified cleared real-coordinate gap. -/
theorem factor_real_lower (J x S a b r A B : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hB : Γ ⊢[PRAAx] le one B)
    (hg : Γ ⊢[PRAAx] le (A*rootGapDenominator S r) (B*realGapNumerator J x S r)) :
    Γ ⊢[PRAAx] lower (qsub (centered J x S a b) r) A B := by
  let z := code (⟨x,S*anchor J⟩ : ZT n) (⟨a,b⟩ : ZT n)
  let g := GaussianRootAlgebra.sub (scale (rawDen r) z) (scale S (rawGaussian r))
  let E := rootGapDenominator S r
  let d := realGapNumerator J x S r
  have hE : Γ ⊢[PRAAx] le one E := positive_product _ _ hS (raw_den_positive r)
  have hleft : Γ ⊢[PRAAx] represents (centered J x S a b) (scale (rawDen r) z) E :=
    represents_rescale _ _ _ _ (ofGaussian_represents _ _ hS)
  have hright : Γ ⊢[PRAAx] represents r (scale S (rawGaussian r)) E :=
    represents_congr (.eqRefl _) (GaussianRootAlgebra.equal_refl _) (mul_comm _ _)
      (represents_rescale _ _ _ _ (raw_represents r))
  have hp := qsub_represents _ _ _ _ _ hE hleft hright
  have hs : Γ ⊢[PRAAx] le (d*d) (normSq g) := real_gap_norm_sq_le J x S a b r
  have half : Γ ⊢[PRAAx] le (A*A*(E*E)) (B*B*(d*d)) :=
    le_congr (by ipra_ring) (by ipra_ring) (Common.mul_le_mul hg hg)
  exact lower_from_representation _ g E A B hE hB hp
    (le_trans half (mul_le_mul_left (B*B) hs))

theorem root_norms_of_real_guard (R J x S a b A B : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B)
    (hg : Γ ⊢[PRAAx] realGuard R J x S A B) :
    Γ ⊢[PRAAx] rootNormGuard R (centered J x S a b) := by
  refine .allI (.impI ?_)
  let s (p : PTm n) := Syn.shift p
  let j : PTm (n+1) := var 0
  let Δ := lt j (length (s R)) :: Γ.map Fm.shift
  have hh : Δ ⊢[PRAAx] realGuard (s R) (s J) (s x) (s S) (s A) (s B) := by
    simpa only [Δ,s,Fm.shift,Syn.shift,subst_realGuard] using hg.shift.wk
  have ha : Δ ⊢[PRAAx] le one (s A) := (Order.shift_one_le hA).wk
  have hb : Δ ⊢[PRAAx] le one (s B) := (Order.shift_one_le hB).wk
  have fl := factor_real_lower (s J) (s x) (s S) (s a) (s b) (entry (s R) j) (s A) (s B)
    (Order.shift_one_le hS).wk hb (real_guard_at _ _ _ _ _ _ j hh Prf.hyp0)
  simpa only [s,j,Δ,Syn.shift,subst_centered] using norm_positive _ _ _ ha hb fl

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedVerticalContourClearance
