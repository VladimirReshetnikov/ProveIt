import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalContourFoldReading
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.OneSidedRectangleResidues
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.OneSidedHorizontalMesh
import IPRADerivations.Foundations.BoundedSyntax

/-! # Exact residue membership for the retained split roots -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRectangleRootSelection

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula bit bounded_reflection formula_subst bit_subst)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open StandardArithmetic (eval_add eval_mul eval_two holds_le eval_sumF eval_inst2)
open StandardGaussianFiniteFolds (eval_numeral)
open StandardGaussian (readGaussian readGaussian_represented readInteger)
open GaussianRationalL1 (rawGaussian rawDen raw_represents raw_den_positive)
open ComplexLogarithmRemainder (re im)
open QuarticTaylorCoefficientReading (eval_anchor)
open OneSidedRectangleIntegral (region)
open OneSidedRectangleResidues (crossed)
open GeneratedExponentTables (block)
open NonprincipalExponentTaylorSplit (roots)
open scoped Fm BigOperators

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The four cleared comparisons on a centered root `r`. The upper and
lower height use the same signed numerator as the horizontal mesh. -/
def crossingSyntax (J S L U r : PTm n) : BFm n :=
  let D := rawDen r
  let w := rawGaussian r
  let x := (re w).pos+QuarticTaylorCoefficientProgram.anchor J*D
  let xNeg := (re w).neg
  let y := (im w).pos
  let yNeg := (im w).neg
  .and (.le (L*D+S*xNeg) (S*x)) (.and (.le x (two*D+xNeg))
    (.and (.le (S*yNeg) (U*D+S*y)) (.le (S*y) (U*D+S*yNeg))))

private theorem subst_crossingSyntax {m : ℕ} (σ : Fin n → PTm m) (J S L U r : PTm n) :
    (crossingSyntax J S L U r).subst σ = crossingSyntax (Syn.subst σ J) (Syn.subst σ S)
      (Syn.subst σ L) (Syn.subst σ U) (Syn.subst σ r) := by
  have hpos (u : ZT n) : Syn.subst σ u.pos = (u.subst σ).pos := rfl
  have hneg (u : ZT n) : Syn.subst σ u.neg = (u.subst σ).neg := rfl
  simp only [crossingSyntax,BFm.subst,BFm.le,PTm.subst_mul,PTm.subst_add,PTm.subst_monus,
    ConciseIPRA.PTm.subst_zero,ConciseIPRA.PTm.subst_succ,hpos,hneg,
    GaussianRationalL1.subst_rawDen,GaussianRationalL1.subst_rawGaussian,
    QuarticTaylorCoefficientProgram.subst_anchor,ComplexLogarithmRemainder.subst_re,
    ComplexLogarithmRemainder.subst_im]

private def crossingTemplate : BFm 5 := crossingSyntax (var 0) (var 1) (var 2) (var 3) (var 4)

/-- The primitive recursive test marks a root occurrence in the closed rectangle. -/
def crossingBit (J S L U r : PTm n) : PTm n := bit crossingTemplate ![J,S,L,U,r]

@[simp] theorem subst_crossingBit {m : ℕ} (σ : Fin n → PTm m) (J S L U r : PTm n) :
    Syn.subst σ (crossingBit J S L U r) = crossingBit (Syn.subst σ J) (Syn.subst σ S)
      (Syn.subst σ L) (Syn.subst σ U) (Syn.subst σ r) := by
  rw [crossingBit,bit_subst,crossingBit]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The exact object iPRA reflection for the cleared rectangle test. -/
theorem crossing_bit_iff (J S L U r : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (crossingBit J S L U r ≐ one) (formula (crossingSyntax J S L U r)) := by
  have h := bounded_reflection (Γ := Γ) crossingTemplate ![J,S,L,U,r]
  rw [← formula_subst,crossingTemplate,subst_crossingSyntax] at h
  exact h

theorem crossing_bit_cases (J S L U r : PTm n) :
    Γ ⊢[PRAAx] (crossingBit J S L U r ≐ zero) ⋎ (crossingBit J S L U r ≐ one) :=
  LeanProofs.IPRA.Foundations.BoundedSyntax.bit_cases crossingTemplate ![J,S,L,U,r]

private theorem crossing_test_scale (J S L U r K : PTm n)
    (hK : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] Fm.iff (formula (crossingSyntax J (K*S) (K*L) (K*U) r))
      (formula (crossingSyntax J S L U r)) := by
  let D := rawDen r
  let w := rawGaussian r
  let x := (re w).pos+QuarticTaylorCoefficientProgram.anchor J*D
  let xNeg := (re w).neg
  let y := (im w).pos
  let yNeg := (im w).neg
  have e : Γ ⊢[PRAAx] (K*S)*x ≐ K*(S*x) := mul_assoc _ _ _
  refine .andI (.impI ?_) (.impI ?_)
  · have h : formula (crossingSyntax J (K*S) (K*L) (K*U) r) :: Γ ⊢[PRAAx]
        le ((K*L)*D+(K*S)*xNeg) ((K*S)*x) ⋏ (le x (two*D+xNeg) ⋏
          (le ((K*S)*yNeg) ((K*U)*D+(K*S)*y) ⋏ le ((K*S)*y) ((K*U)*D+(K*S)*yNeg))) := .hyp0
    have cancel {u v : PTm n}
        (p : formula (crossingSyntax J (K*S) (K*L) (K*U) r) :: Γ ⊢[PRAAx] le (K*u) (K*v)) :
        formula (crossingSyntax J (K*S) (K*L) (K*U) r) :: Γ ⊢[PRAAx] le u v :=
      mul_le_cancel_at (Common.pos_of_one_le hK.wk) p
    exact .andI (cancel (le_congr (by ipra_ring) e.wk h.andE₁))
      (.andI h.andE₂.andE₁ (.andI
        (cancel (le_congr (by ipra_ring) (by ipra_ring) h.andE₂.andE₂.andE₁))
        (cancel (le_congr (by ipra_ring) (by ipra_ring) h.andE₂.andE₂.andE₂))))
  · have h : formula (crossingSyntax J S L U r) :: Γ ⊢[PRAAx]
        le (L*D+S*xNeg) (S*x) ⋏ (le x (two*D+xNeg) ⋏
          (le (S*yNeg) (U*D+S*y) ⋏ le (S*y) (U*D+S*yNeg))) := .hyp0
    exact .andI (le_congr (by ipra_ring) e.eqSymm.wk (mul_le_mul_left K h.andE₁))
      (.andI h.andE₂.andE₁ (.andI
        (le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left K h.andE₂.andE₂.andE₁))
        (le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left K h.andE₂.andE₂.andE₂))))

/-- A positive common refinement leaves every exact crossing bit
unchanged, including roots on a tested boundary. -/
theorem crossing_bit_scale (J S L U r K : PTm n) (hK : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] crossingBit J (K*S) (K*L) (K*U) r ≐ crossingBit J S L U r := by
  let b := crossingBit J S L U r
  let c := crossingBit J (K*S) (K*L) (K*U) r
  have hb := crossing_bit_iff (Γ := Γ) J S L U r
  have hc := crossing_bit_iff (Γ := Γ) J (K*S) (K*L) (K*U) r
  have eq := crossing_test_scale J S L U r K hK
  refine .orE (crossing_bit_cases J S L U r) ?_ ?_
  · have miss : (b ≐ zero) :: Γ ⊢[PRAAx] b ≐ zero := .hyp0
    refine .orE (crossing_bit_cases J (K*S) (K*L) (K*U) r) ?_ ?_
    · exact (Prf.hyp0 : (c ≐ zero) :: (b ≐ zero) :: Γ ⊢[PRAAx] c ≐ zero).eqTrans miss.wk.eqSymm
    · have hit : (c ≐ one) :: (b ≐ zero) :: Γ ⊢[PRAAx] c ≐ one := .hyp0
      have both : (c ≐ one) :: (b ≐ zero) :: Γ ⊢[PRAAx] b ≐ one :=
        .impE hb.andE₂.wk.wk (.impE eq.andE₁.wk.wk (.impE hc.andE₁.wk.wk hit))
      exact .botE _ (Foundations.BoundedReflection.one_ne_zero _ (both.eqSymm.eqTrans miss.wk))
  · have hit : (b ≐ one) :: Γ ⊢[PRAAx] b ≐ one := .hyp0
    have both : (b ≐ one) :: Γ ⊢[PRAAx] c ≐ one :=
      .impE hc.andE₂.wk (.impE eq.andE₂.wk (.impE hb.andE₁.wk hit))
    exact both.eqTrans hit.eqSymm

/-- The physical position of an occurrence returned by the centered split. -/
noncomputable def physicalRoot (r J : PTm n) (e : Fin n → ℕ) : ℂ :=
  readGaussian r e+(QuarticTaylorApproximation.anchor (termValue J e) : ℂ)

private theorem cleared_membership (x xNeg y yNeg D S L U : ℕ) (hD : 0 < D) (hS : 0 < S) :
    (L*D+S*xNeg ≤ S*x ∧ x ≤ 2*D+xNeg ∧ S*yNeg ≤ U*D+S*y ∧ S*y ≤ U*D+S*yNeg) ↔
    (((L : ℝ)/S ≤ ((x : ℝ)-xNeg)/D ∧ ((x : ℝ)-xNeg)/D ≤ 2) ∧
      (-(U : ℝ)/S ≤ ((y : ℝ)-yNeg)/D ∧ ((y : ℝ)-yNeg)/D ≤ (U : ℝ)/S)) := by
  have hs : (0 : ℝ) < S := by exact_mod_cast hS
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  rw [div_le_div_iff₀ hs hd,div_le_iff₀ hd,div_le_div_iff₀ hs hd,div_le_div_iff₀ hd hs]
  have hx₁ : L*D+S*xNeg ≤ S*x ↔ (L : ℝ)*D ≤ ((x : ℝ)-xNeg)*S := by
    rw [← Nat.cast_le (α := ℝ)]
    push_cast
    constructor <;> intro h <;> linarith only [h]
  have hx₂ : x ≤ 2*D+xNeg ↔ (x : ℝ)-xNeg ≤ 2*D := by
    rw [← Nat.cast_le (α := ℝ)]
    push_cast
    constructor <;> intro h <;> linarith only [h]
  have hy₁ : S*yNeg ≤ U*D+S*y ↔ -(U : ℝ)*D ≤ ((y : ℝ)-yNeg)*S := by
    rw [← Nat.cast_le (α := ℝ)]
    push_cast
    constructor <;> intro h <;> linarith only [h]
  have hy₂ : S*y ≤ U*D+S*yNeg ↔ ((y : ℝ)-yNeg)*S ≤ (U : ℝ)*D := by
    rw [← Nat.cast_le (α := ℝ)]
    push_cast
    constructor <;> intro h <;> linarith only [h]
  rw [hx₁,hx₂,hy₁,hy₂]
  tauto

private theorem holds_crossing_iff (J S L U r : PTm n) (e : Fin n → ℕ)
    (hS : 0 < termValue S e) :
    naturalTerms.Holds (formula (crossingSyntax J S L U r)) e ↔
      physicalRoot r J e ∈ region ((termValue L e : ℝ)/termValue S e) 2
        (-(termValue U e : ℝ)/termValue S e) ((termValue U e : ℝ)/termValue S e) := by
  let D := rawDen r
  let w := rawGaussian r
  let x := (re w).pos+QuarticTaylorCoefficientProgram.anchor J*D
  let xNeg := (re w).neg
  let y := (im w).pos
  let yNeg := (im w).neg
  have hD : 0 < termValue D e := (holds_le _ _ e).1
    (naturalTerms_sound (raw_den_positive (Γ := []) r) e (by simp))
  have hd : (0 : ℝ) < termValue D e := by exact_mod_cast hD
  have read := readGaussian_represented r w D e (raw_represents r) hD
  have rx : (physicalRoot r J e).re = ((termValue x e : ℝ)-termValue xNeg e)/termValue D e := by
    have hr := congrArg Complex.re read
    simp only [physicalRoot,Complex.add_re,Complex.natCast_re,x,xNeg,eval_add,eval_mul,eval_anchor,
      Nat.cast_add,Nat.cast_mul]
    simp only [readInteger,w] at hr
    rw [hr]
    field_simp [hd.ne']
    ring
  have ry : (physicalRoot r J e).im = ((termValue y e : ℝ)-termValue yNeg e)/termValue D e := by
    simpa only [physicalRoot,Complex.add_im,Complex.natCast_im,_root_.add_zero,readInteger,y,yNeg] using
      congrArg Complex.im read
  change (naturalTerms.Holds (le (L*D+S*xNeg) (S*x)) e ∧
    naturalTerms.Holds (le x (two*D+xNeg)) e ∧
    naturalTerms.Holds (le (S*yNeg) (U*D+S*y)) e ∧
    naturalTerms.Holds (le (S*y) (U*D+S*yNeg)) e) ↔
    (((termValue L e : ℝ)/termValue S e ≤ (physicalRoot r J e).re ∧ (physicalRoot r J e).re ≤ 2) ∧
      (-(termValue U e : ℝ)/termValue S e ≤ (physicalRoot r J e).im ∧
        (physicalRoot r J e).im ≤ (termValue U e : ℝ)/termValue S e))
  simp only [holds_le,eval_add,eval_mul,eval_two,rx,ry]
  exact cleared_membership _ _ _ _ _ _ _ _ hD hS

/-- Standard reading of the object crossing bit at a positive mesh. -/
theorem read_crossing_bit (J S L U r : PTm n) (e : Fin n → ℕ) (hS : 0 < termValue S e) :
    termValue (crossingBit J S L U r) e = 1 ↔
      physicalRoot r J e ∈ region ((termValue L e : ℝ)/termValue S e) 2
        (-(termValue U e : ℝ)/termValue S e) ((termValue U e : ℝ)/termValue S e) := by
  have sound := naturalTerms_sound (crossing_bit_iff (Γ := []) J S L U r) e (by simp)
  change ((termValue (crossingBit J S L U r) e = 1 →
      naturalTerms.Holds (formula (crossingSyntax J S L U r)) e) ∧
    (naturalTerms.Holds (formula (crossingSyntax J S L U r)) e →
      termValue (crossingBit J S L U r) e = 1)) at sound
  exact (Iff.intro sound.1 sound.2).trans (holds_crossing_iff J S L U r e hS)

/-- The bit at each actual returned occurrence selects exactly the
standard residue index, including all repetitions of a root. -/
theorem retained_crossed_iff (q ordinal J k S L U : PTm n) (e : Fin n → ℕ)
    (hS : 0 < termValue S e) (i : ℕ) :
    let T := entry (block q) ordinal
    let R := roots (sndT T) q (fstT T) J k
    i ∈ crossed (Finset.range (termValue (length R) e))
      (fun j => physicalRoot (entry R (num j)) J e)
      ((termValue L e : ℝ)/termValue S e) 2 (-(termValue U e : ℝ)/termValue S e)
      ((termValue U e : ℝ)/termValue S e) ↔
    i < termValue (length R) e ∧ termValue (crossingBit J S L U (entry R (num i))) e = 1 := by
  simp only [crossed,Finset.mem_filter,Finset.mem_range,read_crossing_bit J S L U _ e hS]



open Classical in
/-- The finite residue sum may be taken over the full list with the
computed mask. This is the reindexing used for a bounded weight fold. -/
theorem sum_crossed_eq_masked {M : Type*} [AddCommMonoid M]
    (J S L U R : PTm n) (e : Fin n → ℕ) (hS : 0 < termValue S e) (f : ℕ → M) :
    (∑ i ∈ crossed (Finset.range (termValue (length R) e)) (fun j => physicalRoot (entry R (num j)) J e)
        ((termValue L e : ℝ)/termValue S e) 2 (-(termValue U e : ℝ)/termValue S e)
        ((termValue U e : ℝ)/termValue S e), f i) =
    ∑ i ∈ Finset.range (termValue (length R) e),
      if termValue (crossingBit J S L U (entry R (num i))) e = 1 then f i else 0 := by
  simp only [crossed,Finset.sum_filter,read_crossing_bit J S L U _ e hS]

private def countData (J S L U R : PTm n) : PTm n := pairT (pairT J S) (pairT (pairT L U) R)

private def countBody : PTm 2 :=
  let d := var 1
  let js := fstT d
  let lu := fstT (sndT d)
  crossingBit (fstT js) (sndT js) (fstT lu) (sndT lu) (entry (sndT (sndT d)) (var 0))

/-- The bounded fold adds the crossing bit of each root occurrence. -/
def crossingCount (J S L U R : PTm n) : PTm n := ap2 (sumF countBody) (length R) (countData J S L U R)

private theorem count_body_at (J S L U R i : PTm n) :
    Γ ⊢[PRAAx] inst2 countBody i (countData J S L U R) ≐ crossingBit J S L U (entry R i) := by
  simp only [countBody,inst2,subst_crossingBit,subst_fstT,subst_sndT,subst_entry,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  have p := fst_pair (Γ := Γ) (pairT J S) (pairT (pairT L U) R)
  have r := snd_pair (Γ := Γ) (pairT J S) (pairT (pairT L U) R)
  ipra_congr (crossingBit (var 0) (var 1) (var 2) (var 3) (entry (var 4) (var 5)) : PTm 6)
    with [p.fstE,p.sndE,r.fstE.fstE,r.fstE.sndE,r.sndE,.eqRefl i] using [countData,subst_crossingBit]

/-- The actual count reads as the cardinality of the standard residue
index set. Occurrences are filtered by index, so multiplicity is preserved. -/
theorem read_crossing_count (J S L U R : PTm n) (e : Fin n → ℕ) (hS : 0 < termValue S e) :
    termValue (crossingCount J S L U R) e =
      (crossed (Finset.range (termValue (length R) e)) (fun i => physicalRoot (entry R (num i)) J e)
        ((termValue L e : ℝ)/termValue S e) 2 (-(termValue U e : ℝ)/termValue S e)
        ((termValue U e : ℝ)/termValue S e)).card := by
  classical
  simp only [crossingCount,eval_sumF,crossed,Finset.card_eq_sum_ones,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  rw [← show termValue (inst2 countBody (num i) (countData J S L U R)) e =
      termValue countBody ![i,termValue (countData J S L U R) e] from
    by simp only [eval_inst2,eval_numeral],StandardArithmetic.eval_eq e (count_body_at (Γ := []) J S L U R (num i))]
  have bitval := naturalTerms_sound (crossing_bit_cases (Γ := []) J S L U (entry R (num i))) e (by simp)
  change termValue (crossingBit J S L U (entry R (num i))) e = 0 ∨
    termValue (crossingBit J S L U (entry R (num i))) e = 1 at bitval
  split
  · exact (read_crossing_bit J S L U _ e hS).2 ‹_›
  · exact bitval.resolve_right fun h => ‹¬ _› ((read_crossing_bit J S L U _ e hS).1 h)

/-- The computed count for the original generated packet and split stage. -/
theorem read_retained_crossing_count (q ordinal J k S L U : PTm n) (e : Fin n → ℕ)
    (hS : 0 < termValue S e) :
    let T := entry (block q) ordinal
    let R := roots (sndT T) q (fstT T) J k
    termValue (crossingCount J S L U R) e =
      (crossed (Finset.range (termValue (length R) e)) (fun i => physicalRoot (entry R (num i)) J e)
        ((termValue L e : ℝ)/termValue S e) 2 (-(termValue U e : ℝ)/termValue S e)
        ((termValue U e : ℝ)/termValue S e)).card :=
  read_crossing_count J S L U _ e hS

/-- The common denominator of the selected report abscissa and height. -/
def meshDenominator (N M : PTm n) : PTm n := num 8*N*M

def leftNumerator (N M a : PTm n) : PTm n := (two*N+a)*M

def heightNumerator (J N M b : PTm n) : PTm n := (J*M+b)*(num 8*N)

/-- The shared-denominator codes read as the two original selected mesh coordinates. -/
theorem read_selected_mesh (J N M a b : PTm n) (e : Fin n → ℕ)
    (hN : 0 < termValue N e) (hM : 0 < termValue M e) :
    let S := meshDenominator N M
    0 < termValue S e ∧
      (termValue (leftNumerator N M a) e : ℝ)/termValue S e =
        OneSidedLeftMesh.abscissa (termValue N e) (termValue a e) ∧
      (termValue (heightNumerator J N M b) e : ℝ)/termValue S e =
        OneSidedHorizontalMesh.height (termValue J e) (termValue M e) (termValue b e) := by
  have hp : 0 < termValue (meshDenominator N M) e := by
    simp only [meshDenominator,eval_mul,eval_numeral]
    exact Nat.mul_pos (Nat.mul_pos (by decide) hN) hM
  have hNr : (0 : ℝ) < termValue N e := by exact_mod_cast hN
  have hMr : (0 : ℝ) < termValue M e := by exact_mod_cast hM
  have left : (termValue (leftNumerator N M a) e : ℝ)/termValue (meshDenominator N M) e =
      OneSidedLeftMesh.abscissa (termValue N e) (termValue a e) := by
    rw [OneSidedLeftMesh.abscissa_eq_nat_ratio hN]
    simp only [leftNumerator,meshDenominator,eval_mul,eval_add,eval_two,eval_numeral,
      Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
  have height : (termValue (heightNumerator J N M b) e : ℝ)/termValue (meshDenominator N M) e =
      OneSidedHorizontalMesh.height (termValue J e) (termValue M e) (termValue b e) := by
    rw [OneSidedHorizontalMesh.height_eq_nat_ratio _ hM]
    simp only [heightNumerator,meshDenominator,eval_mul,eval_add,eval_numeral,
      Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
  exact ⟨hp,left,height⟩

/-- Exact residue count at the original pair of selected mesh indices. -/
theorem read_selected_crossing_count (q ordinal J k N M a b : PTm n) (e : Fin n → ℕ)
    (hN : 0 < termValue N e) (hM : 0 < termValue M e) :
    let T := entry (block q) ordinal
    let R := roots (sndT T) q (fstT T) J k
    let c := OneSidedLeftMesh.abscissa (termValue N e) (termValue a e)
    let h := OneSidedHorizontalMesh.height (termValue J e) (termValue M e) (termValue b e)
    termValue (crossingCount J (meshDenominator N M) (leftNumerator N M a) (heightNumerator J N M b) R) e =
      (crossed (Finset.range (termValue (length R) e)) (fun i => physicalRoot (entry R (num i)) J e)
        c 2 (-h) h).card := by
  obtain ⟨hp,left,height⟩ := read_selected_mesh J N M a b e hN hM
  have h := read_retained_crossing_count q ordinal J k (meshDenominator N M)
    (leftNumerator N M a) (heightNumerator J N M b) e hp
  simpa only [neg_div,left,height] using h

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRectangleRootSelection
