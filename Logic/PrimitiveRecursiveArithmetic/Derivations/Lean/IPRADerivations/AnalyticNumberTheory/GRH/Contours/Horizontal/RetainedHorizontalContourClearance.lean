import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalContourFold

/-! # Checked absolute root clearances on a horizontal edge -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalContourClearance

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Probability.Variance (ad)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open ComplexLogarithmRemainder (code re im normSq normSq_eval scale eval_im_code)
open GaussianRootAlgebra (im_sub im_scale)
open GaussianRationalL1 (rawDen rawGaussian raw_den_positive raw_represents)
open GaussianRationalHorner (represents ofGaussian_represents represents_rescale represents_congr positive_product)
open GaussianRationalMetric (qsub qsub_represents)
open GaussianRationalLowerBounds (lower lower_from_representation norm_positive)
open GaussianRationalReciprocal (normNumerator)
open RetainedHorizontalContourGeometry (centered)
open QuarticTaylorCoefficientProgram (anchor)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The nonnegative numerator of the distance between the horizontal
height and the imaginary coordinate of the indicated returned root. -/
def rootGapNumerator (S tpos tneg r : PTm n) : PTm n :=
  let g := im (rawGaussian r)
  ad (rawDen r*tpos+S*g.neg) (rawDen r*tneg+S*g.pos)

/-- Common denominator of the exact height and the exact root reading. -/
def rootGapDenominator (S r : PTm n) : PTm n := S*rawDen r

ipra_subst rootGapNumerator [ComplexLogarithmRemainder.im,GaussianRationalL1.subst_rawDen,
  GaussianRationalL1.subst_rawGaussian]
ipra_subst rootGapDenominator

/-- A single rational clearance can be tested against all root
occurrences without evaluating any horizontal Horner rows. -/
def heightGuard (R S tpos tneg A B : PTm n) : Fm PTm n :=
  let r := entry (Syn.shift R) (var 0)
  .all (lt (var 0) (length (Syn.shift R)) ⟶
    le (Syn.shift A*rootGapDenominator (Syn.shift S) r)
      (Syn.shift B*rootGapNumerator (Syn.shift S) (Syn.shift tpos) (Syn.shift tneg) r))

ipra_subst heightGuard [Syn.subst_shift,Syn.shift_subst]

theorem height_guard_at (R S tpos tneg A B i : PTm n)
    (hg : Γ ⊢[PRAAx] heightGuard R S tpos tneg A B)
    (hi : Γ ⊢[PRAAx] lt i (length R)) :
    let r := entry R i
    Γ ⊢[PRAAx] le (A*rootGapDenominator S r) (B*rootGapNumerator S tpos tneg r) := by
  have rule : Γ ⊢[PRAAx] lt i (length R) ⟶
      le (A*rootGapDenominator S (entry R i)) (B*rootGapNumerator S tpos tneg (entry R i)) := by
    simpa only [heightGuard,Fm.subst_imp,subst_lt,subst_length,subst_le,PTm.subst_mul,
      subst_rootGapNumerator,subst_rootGapDenominator,subst_entry,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
      using hg.allE i
  exact Prf.impE rule hi

private theorem gap_norm_sq_le (J x S tpos tneg r : PTm n) :
    let z := code (⟨x,S*anchor J⟩ : ZT n) (⟨tpos,tneg⟩ : ZT n)
    let g := GaussianRootAlgebra.sub (scale (rawDen r) z) (scale S (rawGaussian r))
    let d := rootGapNumerator S tpos tneg r
    Γ ⊢[PRAAx] le (d*d) (normSq g) := by
  let z := code (⟨x,S*anchor J⟩ : ZT n) (⟨tpos,tneg⟩ : ZT n)
  let g := GaussianRootAlgebra.sub (scale (rawDen r) z) (scale S (rawGaussian r))
  let p := rawDen r*tpos+S*(im (rawGaussian r)).neg
  let q := rawDen r*tneg+S*(im (rawGaussian r)).pos
  let d := rootGapNumerator S tpos tneg r
  let a := ad (re g).pos (re g).neg
  have him : ZT.toZ Γ (im g) = ZT.toZ Γ (⟨p,q⟩ : ZT n) := by
    dsimp only [g,z]
    rw [im_sub,im_scale,im_scale,eval_im_code]
    simp only [p,q,ZT.toZ]
    ipra_simps
    ring
  have ha := sq_nat (Γ := Γ) (re g)
  have hd := sq_nat (Γ := Γ) (⟨p,q⟩ : ZT n)
  rw [ZT.toZ_sq] at ha hd
  have eq : Γ ⊢[PRAAx] normSq g ≐ a*a+d*d := by
    apply deriveNat
    rw [normSq_eval,him,ha,hd]
    change Groth.ι (Q.mk Γ (a*a))+Groth.ι (Q.mk Γ (d*d)) = _
    rw [Q.mk_add,map_add]
  exact le_congr (.eqRefl _) eq.eqSymm (le_add_left _ _)

/-- Every horizontal query has at least the certified absolute height
clearance from the same returned root. Its real part is arbitrary. -/
theorem factor_lower (J x S tpos tneg r A B : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hB : Γ ⊢[PRAAx] le one B)
    (hg : Γ ⊢[PRAAx] le (A*rootGapDenominator S r) (B*rootGapNumerator S tpos tneg r)) :
    Γ ⊢[PRAAx] lower (qsub (centered J x S tpos tneg) r) A B := by
  let z := code (⟨x,S*anchor J⟩ : ZT n) (⟨tpos,tneg⟩ : ZT n)
  let g := GaussianRootAlgebra.sub (scale (rawDen r) z) (scale S (rawGaussian r))
  let E := rootGapDenominator S r
  let d := rootGapNumerator S tpos tneg r
  have hr := raw_den_positive (Γ := Γ) r
  have hE : Γ ⊢[PRAAx] le one E := positive_product _ _ hS hr
  have hleft : Γ ⊢[PRAAx] represents (centered J x S tpos tneg) (scale (rawDen r) z) E :=
    represents_rescale _ _ _ _ (ofGaussian_represents _ _ hS)
  have hright : Γ ⊢[PRAAx] represents r (scale S (rawGaussian r)) E :=
    represents_congr (.eqRefl _) (GaussianRootAlgebra.equal_refl _) (mul_comm _ _)
      (represents_rescale _ _ _ _ (raw_represents r))
  have hp := qsub_represents _ _ _ _ _ hE hleft hright
  have hs : Γ ⊢[PRAAx] le (d*d) (normSq g) := gap_norm_sq_le J x S tpos tneg r
  have half : Γ ⊢[PRAAx] le (A*A*(E*E)) (B*B*(d*d)) :=
    le_congr (by ipra_ring) (by ipra_ring) (Common.mul_le_mul hg hg)
  exact lower_from_representation _ g E A B hE hB hp
    (le_trans half (mul_le_mul_left (B*B) hs))


open GaussianRationalProductWitness
  (numeratorBody numeratorProduct denominatorProduct numerator_at denominator_positive
    norm_product_represents normNumerator_congr)
open GaussianRationalReconstruction (product evaluate_congr)
open GaussianRationalHorner (qmul evaluate)
open GeneratedExponentTables (block)
open NonprincipalExponentTaylorSplit (source roots leading status)
open QuadraticTaylorSplit (horizon splitStage)
open RetainedTaylorRightEdgeSplitMargin (buffer root_product_at)
open RetainedHorizontalContourGeometry (rowCount subst_rowCount subst_centered)
open RetainedHorizontalContourFold (queryRows weightRows subst_queryRows query_lookup denominatorGuard horizontal_fold_eq)
open RetainedRightContourRootSum (quotientFold perRootFold)

/-- Every factor at one exact query has positive squared numerator. -/
def rootNormGuard (R z : PTm n) : Fm PTm n :=
  .all (lt (var 0) (length (Syn.shift R)) ⟶
    le one (normNumerator (qsub (Syn.shift z) (entry (Syn.shift R) (var 0)))))

ipra_subst rootNormGuard [Syn.subst_shift,Syn.shift_subst]

private theorem product_numerator_guard (R z : PTm n)
    (hg : Γ ⊢[PRAAx] rootNormGuard R z) :
    Γ ⊢[PRAAx] RationalProductWitness.denominatorGuard numeratorBody (length R)
      (GaussianRationalProductWitness.data R (length R) z) := by
  refine .allI (.impI ?_)
  let s (p : PTm n) := Syn.shift p
  let j : PTm (n+1) := var 0
  let N := length (s R)
  let Δ := lt j N :: Γ.map Fm.shift
  let i := monus N (succ j)
  have hi : Δ ⊢[PRAAx] lt i N := Common.monus_succ_lt _ _ Prf.hyp0
  have hg' : Δ ⊢[PRAAx] rootNormGuard (s R) (s z) := by
    simpa only [Δ,s,Syn.shift,Fm.shift,subst_rootNormGuard] using hg.shift.wk
  have rule : Δ ⊢[PRAAx] lt i N ⟶ le one (normNumerator (qsub (s z) (entry (s R) i))) := by
    simpa only [Δ,N,rootNormGuard,Fm.subst_imp,subst_lt,subst_length,subst_le,
      GaussianRationalReciprocal.subst_normNumerator,GaussianRationalMetric.subst_qsub,subst_entry,
      Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero,one,ConciseIPRA.PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero] using hg'.allE i
  have eq := numerator_at (Γ := Δ) (s R) N (s z) j
  simpa only [Δ,s,j,N,Syn.shift,subst_length,GaussianRationalProductWitness.subst_data]
    using le_congr (.eqRefl one) eq.eqSymm (Prf.impE rule hi)

private theorem root_product_lower (R z : PTm n) (hg : Γ ⊢[PRAAx] rootNormGuard R z) :
    let N := length R
    Γ ⊢[PRAAx] lower (product R N z) one (denominatorProduct R N z N) := by
  let N := length R
  let X := numeratorProduct R N z N
  let D := denominatorProduct R N z N
  have hx : Γ ⊢[PRAAx] le one X :=
    RationalProductWitness.denominator_product_positive _ _ _ (product_numerator_guard R z hg)
  have hd : Γ ⊢[PRAAx] le one D := denominator_positive _ _ _ _
  have clear : Γ ⊢[PRAAx] le (D*(one*one)) (X*(D*D)) := by
    have base := mul_le_mul_left D hd
    exact le_trans (le_congr (by ipra_ring) (.eqRefl _) base)
      (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ hx))
  exact GaussianRationalMetric.comparison_of_cleared _ _ _ _ _ _ (positive_product _ _ hd hd) hd
    (GaussianRationalMetric.squared_tolerance_represents one D hd)
    (norm_product_represents R N z N) clear

private theorem lower_of_raw_norm (q : PTm n) (hq : Γ ⊢[PRAAx] le one (normNumerator q)) :
    Γ ⊢[PRAAx] lower q one (rawDen q) := by
  let D := rawDen q
  have hd := raw_den_positive (Γ := Γ) q
  exact lower_from_representation _ _ _ _ _ hd hd (raw_represents q)
    (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left (D*D) hq))

/-- A successful split transfers nonzero factors at one query to the
norm numerator of the actual stored Horner value. -/
theorem value_nonzero_of_root_norms (q ordinal J k z : PTm n)
    (hs : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] status (sndT T) q (fstT T) J k ≐ one)
    (hg : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] rootNormGuard (roots (sndT T) q (fstT T) J k) z) :
    Γ ⊢[PRAAx] le one (normNumerator (evaluate (buffer q ordinal J k) z)) := by
  let T := entry (block q) ordinal
  let C := source (sndT T) q (fstT T) J (succ k)
  let H := horizon q J (succ k)
  let τ := splitStage q J k
  let R := roots (sndT T) q (fstT T) J k
  let l := leading (sndT T) q (fstT T) J k
  let N := length R
  let D := denominatorProduct R N z N
  let p := product R N z
  have htag : Γ ⊢[PRAAx] GaussianTaylorSplitCore.status C H ≐ one :=
    (GaussianTaylorSplitCore.returned_status C H τ).eqSymm.eqTrans hs
  have e : Γ ⊢[PRAAx] l ≐ GaussianTaylorSplitCore.lead C H :=
    GaussianTaylorSplitCore.success_lead C H τ htag
  have hl : Γ ⊢[PRAAx] le one (normNumerator l) :=
    le_congr (.eqRefl _) (normNumerator_congr e).eqSymm (GaussianTaylorSplitCore.lead_positive C H htag)
  have hn := root_product_lower R z hg
  have hDl := raw_den_positive (Γ := Γ) l
  have hDr : Γ ⊢[PRAAx] le one D := denominator_positive _ _ _ _
  have out : Γ ⊢[PRAAx] lower (qmul l p) (one*one) (rawDen l*D) :=
    GaussianRationalLowerBounds.product_lower _ _ _ _ _ _ hDl hDr (lower_of_raw_norm l hl) hn
  have hp := norm_positive (qmul l p) (one*one) (rawDen l*D)
    (positive_product _ _ (le_refl _) (le_refl _)) (positive_product _ _ hDl hDr) out
  exact le_congr (.eqRefl _) (normNumerator_congr (root_product_at q ordinal J k z hs)).eqSymm hp

/-- Positive height clearance of all literal returned roots forces the
actual horizontal Horner denominator to be nonzero. The successful split
supplies the additional leading-factor guard. -/
theorem horizontal_value_nonzero (q ordinal J k x S tpos tneg A B : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B)
    (hs : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] status (sndT T) q (fstT T) J k ≐ one)
    (hg : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] heightGuard (roots (sndT T) q (fstT T) J k) S tpos tneg A B) :
    Γ ⊢[PRAAx] le one
      (normNumerator (evaluate (buffer q ordinal J k) (centered J x S tpos tneg))) := by
  refine value_nonzero_of_root_norms q ordinal J k (centered J x S tpos tneg) hs ?_
  refine .allI (.impI ?_)
  let s (p : PTm n) := Syn.shift p
  let j : PTm (n+1) := var 0
  let T := entry (block q) ordinal
  let R := roots (sndT T) q (fstT T) J k
  let Δ := lt j (length (s R)) :: Γ.map Fm.shift
  have hh : Δ ⊢[PRAAx] heightGuard (s R) (s S) (s tpos) (s tneg) (s A) (s B) := by
    simpa only [Δ,R,T,s,Fm.shift,Syn.shift,subst_heightGuard,NonprincipalExponentTaylorSplit.subst_roots,
      GeneratedExponentTables.subst_block,subst_fstT,subst_sndT,subst_entry] using hg.shift.wk
  have ha : Δ ⊢[PRAAx] le one (s A) := (Order.shift_one_le hA).wk
  have hb : Δ ⊢[PRAAx] le one (s B) := (Order.shift_one_le hB).wk
  have fl := factor_lower (s J) (s x) (s S) (s tpos) (s tneg) (entry (s R) j) (s A) (s B)
    (Order.shift_one_le hS).wk hb (height_guard_at _ _ _ _ _ _ j hh Prf.hyp0)
  simpa only [R,T,s,j,Δ,Syn.shift,subst_centered] using norm_positive _ _ _ ha hb fl

/-- A single clearance test for an edge pays all exact coded quotient
denominators on that edge, with no test at individual real coordinates. -/
theorem horizontal_denominator_guard (q ordinal J k S L tpos tneg A B : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B)
    (hs : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] status (sndT T) q (fstT T) J k ≐ one)
    (hg : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] heightGuard (roots (sndT T) q (fstT T) J k) S tpos tneg A B) :
    Γ ⊢[PRAAx] denominatorGuard (buffer q ordinal J k)
      (queryRows J S L tpos tneg) (rowCount S L) := by
  refine .allI (.impI ?_)
  let s (p : PTm n) := Syn.shift p
  let j : PTm (n+1) := var 0
  let Δ := lt j (rowCount (s S) (s L)) :: Γ.map Fm.shift
  let T := entry (block (s q)) (s ordinal)
  let V := queryRows (s J) (s S) (s L) (s tpos) (s tneg)
  let z := centered (s J) (s L+j) (s S) (s tpos) (s tneg)
  have hSs : Δ ⊢[PRAAx] le one (s S) := (Order.shift_one_le hS).wk
  have hAs : Δ ⊢[PRAAx] le one (s A) := (Order.shift_one_le hA).wk
  have hBs : Δ ⊢[PRAAx] le one (s B) := (Order.shift_one_le hB).wk
  have hss : Δ ⊢[PRAAx] status (sndT T) (s q) (fstT T) (s J) (s k) ≐ one := by
    simpa only [Δ,s,T,Syn.shift,Fm.shift,Fm.subst_eq,NonprincipalExponentTaylorSplit.subst_status,
      GeneratedExponentTables.subst_block,subst_fstT,subst_sndT,subst_entry,one,ConciseIPRA.PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero] using hs.shift.wk
  have hgs : Δ ⊢[PRAAx] heightGuard (roots (sndT T) (s q) (fstT T) (s J) (s k))
      (s S) (s tpos) (s tneg) (s A) (s B) := by
    simpa only [Δ,s,T,Syn.shift,Fm.shift,subst_heightGuard,NonprincipalExponentTaylorSplit.subst_roots,
      GeneratedExponentTables.subst_block,subst_fstT,subst_sndT,subst_entry] using hg.shift.wk
  have hn := horizontal_value_nonzero (s q) (s ordinal) (s J) (s k) (s L+j) (s S) (s tpos) (s tneg)
    (s A) (s B) hSs hAs hBs hss hgs
  have ev := evaluate_congr (.eqRefl (buffer (s q) (s ordinal) (s J) (s k)))
    (query_lookup (s J) (s S) (s L) (s tpos) (s tneg) j (Prf.hyp0 : Δ ⊢[PRAAx] lt j (rowCount (s S) (s L))))
  simpa only [Δ,s,j,V,z,Syn.shift,subst_rowCount,subst_queryRows,RetainedTaylorRightEdgeSplitMargin.buffer,
    GaussianTaylorSplitCore.subst_returnedPolynomial,NonprincipalExponentTaylorSplit.subst_source,
    QuadraticTaylorSplit.subst_horizon,QuadraticTaylorSplit.subst_splitStage,GeneratedExponentTables.subst_block,
    subst_fstT,subst_sndT,subst_entry,ConciseIPRA.PTm.subst_succ,
    GaussianRationalReciprocal.normNumerator,GaussianRationalProductWitness.normNumerator]
      using le_congr (.eqRefl one) (normNumerator_congr ev).eqSymm hn

/-- The exact horizontal contour quotient is the root-first fold as soon
as the returned root list passes the absolute height clearance test. -/
theorem horizontal_fold_of_clearance (p y h q ordinal J k S L tpos tneg A B : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B)
    (hs : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] status (sndT T) q (fstT T) J k ≐ one)
    (hg : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] heightGuard (roots (sndT T) q (fstT T) J k) S tpos tneg A B) :
    let T := entry (block q) ordinal
    let R := roots (sndT T) q (fstT T) J k
    let V := queryRows J S L tpos tneg
    let W := weightRows p y h S L tpos tneg
    Γ ⊢[PRAAx] quotientFold (buffer q ordinal J k) V W (rowCount S L) ≐
      perRootFold R V W (rowCount S L) :=
  horizontal_fold_eq p y h q ordinal J k S L tpos tneg hs
    (horizontal_denominator_guard q ordinal J k S L tpos tneg A B hS hA hB hs hg)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalContourClearance
