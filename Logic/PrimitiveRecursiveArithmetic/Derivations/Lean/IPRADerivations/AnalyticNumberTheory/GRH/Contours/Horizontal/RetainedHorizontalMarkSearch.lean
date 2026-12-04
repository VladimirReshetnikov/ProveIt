import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalPassingMark
import IPRADerivations.Foundations.BoundedSyntax
import IPRADerivations.Core.SearchParameters

/-!
# Bounded selection on the prescribed horizontal mark grid

The primitive-recursive search checks both height guards and the original
paired integer budget at each reported mark. It uses the same disk masks,
precision clocks, and logarithmic enclosure as the passing-mark theorem.
-/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 2100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalMarkSearch

open_ipra
open LeanProofs.IPRA.Foundations.BoundedSyntax
  (BFm formula bit bit_subst bit_cases formula_subst bounded_reflection)
open LeanProofs.IPRA.Search.Finite (applyBody mu subst_mu search_spec search_found)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open RetainedHorizontalContourClearance (heightGuard rootGapNumerator rootGapDenominator
  subst_rootGapNumerator subst_rootGapDenominator)
open RetainedHorizontalCostSample (subst_reportHeightDivisions subst_safetyDenominator)
open RetainedSelectedMeshSchedule (reportHeightDivisions safetyDenominator)
open RetainedHorizontalPassingMark (accepts quadratureCount valueRounding exists_passing_mark_of_disks)
open RetainedHorizontalCostDiskMask (physicalCenter)
open RetainedRectangleRootSelection (physicalRoot)
open OneSidedSplitPolynomial (splitPolynomial)
open OneSidedRadiusChoice (radiusChoice)
open StandardGaussian (readGaussian)
open RetainedHorizontalReportCharge (denominator lowerNumerator upperNumerator
  subst_denominator subst_lowerNumerator subst_upperNumerator)
open RetainedHorizontalCostFold (signedCostSyntax subst_signedCostSyntax)
open StandardArithmetic (holds_le)
open StandardGaussianFiniteFolds (eval_numeral)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def heightSyntax (R M U V G : PTm n) : BFm n :=
  let r := entry (Syn.shift R) (var 0)
  .all (length R)
    (BFm.le (one*rootGapDenominator (Syn.shift M) r)
      (Syn.shift G*rootGapNumerator (Syn.shift M) (Syn.shift U) (Syn.shift V) r))

private theorem subst_heightSyntax {m : ℕ} (σ : Fin n → PTm m) (R M U V G : PTm n) :
    (heightSyntax R M U V G).subst σ =
      heightSyntax (Syn.subst σ R) (Syn.subst σ M) (Syn.subst σ U) (Syn.subst σ V) (Syn.subst σ G) := by
  simp only [heightSyntax, BFm.subst, BFm.le, PTm.subst_monus, PTm.subst_mul, subst_length,
    subst_rootGapNumerator, subst_rootGapDenominator, subst_entry, Syn.subst_var, Syn.up_zero,
    Syn.subst_shift, Syn.shift_subst, Syn.up_succ, one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

private def markSyntax (b J R a c Q W B lo hi : PTm n) : BFm n :=
  let M := reportHeightDivisions R
  let U := J*M+b
  let G := safetyDenominator R
  .and (heightSyntax R M U zero G)
    (.and (heightSyntax R M zero U G) (signedCostSyntax J R a c b Q W B lo hi))

private theorem subst_markSyntax {m : ℕ} (σ : Fin n → PTm m) (b J R a c Q W B lo hi : PTm n) :
    (markSyntax b J R a c Q W B lo hi).subst σ =
      markSyntax (Syn.subst σ b) (Syn.subst σ J) (Syn.subst σ R) (Syn.subst σ a) (Syn.subst σ c)
        (Syn.subst σ Q) (Syn.subst σ W) (Syn.subst σ B) (Syn.subst σ lo) (Syn.subst σ hi) := by
  simp only [markSyntax, BFm.subst, subst_heightSyntax, subst_signedCostSyntax, subst_reportHeightDivisions,
    subst_safetyDenominator, PTm.subst_mul, PTm.subst_add, ConciseIPRA.PTm.subst_zero]

private def markTemplate : BFm 10 :=
  markSyntax (var 0) (var 1) (var 2) (var 3) (var 4)
    (var 5) (var 6) (var 7) (var 8) (var 9)

private def markBit (b J R a c Q W B lo hi : PTm n) : PTm n :=
  bit markTemplate ![b,J,R,a,c,Q,W,B,lo,hi]

private theorem mark_reflection (b J R a c Q W B lo hi : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (markBit b J R a c Q W B lo hi ≐ one)
      (formula (markSyntax b J R a c Q W B lo hi)) := by
  simpa only [markBit, ← formula_subst, markTemplate, subst_markSyntax, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons, vec10_5, vec10_6, vec10_7, vec10_8, vec10_9] using
    bounded_reflection (Γ := Γ) markTemplate ![b,J,R,a,c,Q,W,B,lo,hi]

private def searchBody : PTm 10 :=
  monus one (markBit (var 0) (var 1) (var 2) (var 3) (var 4)
    (var 5) (var 6) (var 7) (var 8) (var 9))

private theorem body_at (b J R a c Q W B lo hi : PTm n) :
    applyBody searchBody b ![J,R,a,c,Q,W,B,lo,hi] =
      monus one (markBit b J R a c Q W B lo hi) := by
  simp only [applyBody, searchBody, markBit, PTm.subst_monus, one, ConciseIPRA.PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero, bit_subst]
  congr
  funext j
  fin_cases j <;> rfl

private theorem body_zero (b J R a c Q W B lo hi : PTm n)
    (h : Γ ⊢[PRAAx] formula (markSyntax b J R a c Q W B lo hi)) :
    Γ ⊢[PRAAx] applyBody searchBody b ![J,R,a,c,Q,W,B,lo,hi] ≐ zero := by
  rw [body_at]
  exact (congrMonus (.eqRefl _) ((mark_reflection b J R a c Q W B lo hi).iffMpr h)).eqTrans (monus_self one)

private theorem accepted_of_body_zero (b J R a c Q W B lo hi : PTm n)
    (h : Γ ⊢[PRAAx] applyBody searchBody b ![J,R,a,c,Q,W,B,lo,hi] ≐ zero) :
    Γ ⊢[PRAAx] formula (markSyntax b J R a c Q W B lo hi) := by
  rw [body_at] at h
  refine .orE (LeanProofs.IPRA.Foundations.BoundedSyntax.bit_cases markTemplate ![b,J,R,a,c,Q,W,B,lo,hi]) ?_
    ((mark_reflection b J R a c Q W B lo hi).wk.iffMp Prf.hyp0)
  have e : (markBit b J R a c Q W B lo hi ≐ zero) :: Γ ⊢[PRAAx]
      monus one (markBit b J R a c Q W B lo hi) ≐ one :=
    (congrMonus (.eqRefl _) Prf.hyp0).eqTrans (monus_zero one)
  exact succ_ne_zero' _ (e.eqSymm.eqTrans h.wk)

/-- Exactly the three original checks at a proposed mark. -/
def eligible (q J R a c b : PTm n) : Fm PTm n :=
  let M := reportHeightDivisions R
  let U := J*M+b
  let G := safetyDenominator R
  heightGuard R M U zero one G ⋏ (heightGuard R M zero U one G ⋏ accepts q J R a c b)

private theorem formula_heightSyntax (R M U V G : PTm n) :
    formula (heightSyntax R M U V G) = heightGuard R M U V one G := by
  simp only [heightSyntax, heightGuard, formula, BFm.le, le, Syn.shift, subst_length, one,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

private def clearanceSyntax (J R b : PTm n) : BFm n :=
  let M := reportHeightDivisions R
  let U := J*M+b
  let G := safetyDenominator R
  .and (heightSyntax R M U zero G) (heightSyntax R M zero U G)

private theorem subst_clearanceSyntax {m : ℕ} (σ : Fin n → PTm m) (J R b : PTm n) :
    (clearanceSyntax J R b).subst σ =
      clearanceSyntax (Syn.subst σ J) (Syn.subst σ R) (Syn.subst σ b) := by
  simp only [clearanceSyntax, BFm.subst, subst_heightSyntax, subst_reportHeightDivisions,
    subst_safetyDenominator, PTm.subst_mul, PTm.subst_add, ConciseIPRA.PTm.subst_zero]

private def clearanceTemplate : BFm 3 := clearanceSyntax (var 0) (var 1) (var 2)

/-- The bit for both literal signed height clearances on the original grid. -/
def clearanceBit (J R b : PTm n) : PTm n := bit clearanceTemplate ![J,R,b]

ipra_subst clearanceBit [bit_subst]

theorem clearance_bit_cases (J R b : PTm n) :
    Γ ⊢[PRAAx] (clearanceBit J R b ≐ zero) ⋎ (clearanceBit J R b ≐ one) :=
  LeanProofs.IPRA.Foundations.BoundedSyntax.bit_cases clearanceTemplate ![J,R,b]

theorem clearance_bit_reflect (J R b : PTm n) :
    let M := reportHeightDivisions R
    let U := J*M+b
    let G := safetyDenominator R
    Γ ⊢[PRAAx] Fm.iff (clearanceBit J R b ≐ one)
      (heightGuard R M U zero one G ⋏ heightGuard R M zero U one G) := by
  have reflected : Γ ⊢[PRAAx] Fm.iff (clearanceBit J R b ≐ one) (formula (clearanceSyntax J R b)) := by
    simpa only [clearanceBit, ← formula_subst, clearanceTemplate, subst_clearanceSyntax, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using
      bounded_reflection (Γ := Γ) clearanceTemplate ![J,R,b]
  simpa only [clearanceSyntax, formula, formula_heightSyntax] using reflected

private theorem eligible_formula (q J R a c b : PTm n) :
    formula (markSyntax b J R a c (quadratureCount R) (valueRounding R) (denominator q J (num 16))
      (lowerNumerator q J (num 16)) (upperNumerator q J (num 16))) = eligible q J R a c b := by
  simp only [markSyntax, formula, formula_heightSyntax, eligible]
  rfl

private def parameters (q J R a c : PTm n) : Fin 9 → PTm n :=
  ![J,R,a,c,quadratureCount R,valueRounding R,denominator q J (num 16),
    lowerNumerator q J (num 16),upperNumerator q J (num 16)]

/-- Returns the first eligible original mark. Failure has the sentinel one past the final mark. -/
def findMark (q J R a c : PTm n) : PTm n :=
  mu searchBody (succ (reportHeightDivisions R)) (parameters q J R a c)

ipra_subst valueRounding [subst_length, ConciseIPRA.PTm.subst_succ]
ipra_subst quadratureCount [subst_safetyDenominator, subst_valueRounding]

@[simp] theorem subst_findMark {m : ℕ} (σ : Fin n → PTm m) (q J R a c : PTm n) :
    Syn.subst σ (findMark q J R a c) =
      findMark (Syn.subst σ q) (Syn.subst σ J) (Syn.subst σ R) (Syn.subst σ a) (Syn.subst σ c) := by
  simp only [findMark, subst_mu, subst_reportHeightDivisions, ConciseIPRA.PTm.subst_succ]
  congr 1
  funext i
  fin_cases i
  · rfl
  · rfl
  · rfl
  · rfl
  · exact subst_quadratureCount σ R
  · exact subst_valueRounding σ R
  · change Syn.subst σ (denominator q J (num 16)) = denominator (Syn.subst σ q) (Syn.subst σ J) (num 16)
    simpa only [PTm.subst_num] using subst_denominator σ q J (num 16)
  · change Syn.subst σ (lowerNumerator q J (num 16)) = lowerNumerator (Syn.subst σ q) (Syn.subst σ J) (num 16)
    simpa only [PTm.subst_num] using subst_lowerNumerator σ q J (num 16)
  · change Syn.subst σ (upperNumerator q J (num 16)) = upperNumerator (Syn.subst σ q) (Syn.subst σ J) (num 16)
    simpa only [PTm.subst_num] using subst_upperNumerator σ q J (num 16)

@[simp] theorem subst_eligible {m : ℕ} (σ : Fin n → PTm m) (q J R a c b : PTm n) :
    (eligible q J R a c b).subst σ =
      eligible (Syn.subst σ q) (Syn.subst σ J) (Syn.subst σ R) (Syn.subst σ a) (Syn.subst σ c) (Syn.subst σ b) := by
  simp only [← eligible_formula, ← formula_subst, subst_markSyntax, subst_quadratureCount,
    subst_valueRounding, subst_denominator, subst_lowerNumerator, subst_upperNumerator, PTm.subst_num]

theorem find_mark_accepted (q J R a c : PTm n)
    (h : Γ ⊢[PRAAx] le (findMark q J R a c) (reportHeightDivisions R)) :
    Γ ⊢[PRAAx] eligible q J R a c (findMark q J R a c) := by
  let b := findMark q J R a c
  have spec := search_spec (Γ := Γ) searchBody (succ (reportHeightDivisions R)) b (parameters q J R a c)
  rw [← eligible_formula]
  exact accepted_of_body_zero b J R a c (quadratureCount R) (valueRounding R) (denominator q J (num 16))
    (lowerNumerator q J (num 16)) (upperNumerator q J (num 16))
    (spec.andE₂.andE₁.impE (Order.lt_succ_of_le h))

/-- In iPRA an eligible mark guarantees that the computed result is eligible
and no later than the supplied mark. -/
theorem find_mark_of_witness (q J R a c b : PTm n)
    (hb : Γ ⊢[PRAAx] le b (reportHeightDivisions R)) (h : Γ ⊢[PRAAx] eligible q J R a c b) :
    let j := findMark q J R a c
    Γ ⊢[PRAAx] le j b ⋏ (le j (reportHeightDivisions R) ⋏ eligible q J R a c j) := by
  intro j
  rw [← eligible_formula] at h
  have first := search_found (N := succ (reportHeightDivisions R))
    (body_zero b J R a c (quadratureCount R) (valueRounding R)
      (denominator q J (num 16)) (lowerNumerator q J (num 16)) (upperNumerator q J (num 16)) h)
    (Order.lt_succ_of_le hb)
  have within := Order.le_of_lt_succ first.andE₁
  exact .andI first.andE₂.andE₂ (.andI within (find_mark_accepted q J R a c within))

/-- The object existential over the prescribed mesh. -/
def eligibleExists (q J R a c : PTm n) : Fm PTm n :=
  .ex (le (var 0) (reportHeightDivisions (Syn.shift R)) ⋏
    eligible (Syn.shift q) (Syn.shift J) (Syn.shift R) (Syn.shift a) (Syn.shift c) (var 0))

/-- An internal existence derivation suffices to use the computed mark. -/
theorem find_mark_of_exists (q J R a c : PTm n) (h : Γ ⊢[PRAAx] eligibleExists q J R a c) :
    let b := findMark q J R a c
    Γ ⊢[PRAAx] le b (reportHeightDivisions R) ⋏ eligible q J R a c b := by
  intro b
  refine .exE h ?_
  let sh (v : PTm n) := Syn.shift v
  let i : PTm (n+1) := var 0
  let A := le i (reportHeightDivisions (sh R)) ⋏ eligible (sh q) (sh J) (sh R) (sh a) (sh c) i
  let Δ := A :: Γ.map Fm.shift
  have witness : Δ ⊢[PRAAx] A := Prf.hyp0
  have select := find_mark_of_witness (sh q) (sh J) (sh R) (sh a) (sh c) i witness.andE₁ witness.andE₂
  simpa only [b, Δ, A, sh, i, Fm.shift, Syn.shift, Fm.subst_and, subst_le, subst_findMark, subst_eligible,
    subst_reportHeightDivisions] using select.andE₂

/-- Standard-model reading of the exact iPRA search from a passing mark. -/
theorem read_find_mark_of_witness (q J R a c : PTm n) (e : Fin n → ℕ) (b : ℕ)
    (hb : b ≤ termValue (reportHeightDivisions R) e)
    (h : naturalTerms.Holds (eligible q J R a c (num b)) e) :
    let j := findMark q J R a c
    termValue j e ≤ b ∧ termValue j e ≤ termValue (reportHeightDivisions R) e ∧
      naturalTerms.Holds (eligible q J R a c j) e := by
  intro j
  let bound := le (num b) (reportHeightDivisions R)
  let passed := eligible q J R a c (num b)
  have rule := find_mark_of_witness (Γ := [bound,passed]) q J R a c (num b) Prf.hyp0 Prf.hyp1
  have btrue : naturalTerms.Holds bound e := (holds_le _ _ e).2 (by simpa only [bound, eval_numeral] using hb)
  have v := naturalTerms_sound rule e (by simp [bound, passed, btrue, h])
  have first := (holds_le j (num b) e).1 v.1
  exact ⟨by simpa only [eval_numeral] using first, (holds_le j (reportHeightDivisions R) e).1 v.2.1, v.2.2⟩

/-- The original disk estimates give radii for which the computed search
returns an eligible mark on the prescribed mesh. -/
theorem read_find_mark_of_disks (q J R leading : PTm n) (e : Fin n → ℕ)
    (hq : 0 < termValue q e) :
    let n := termValue (length R) e
    let α := fun j => physicalRoot (entry R (num j)) J e
    let center := fun top => physicalCenter (termValue J e) top
    let p := splitPolynomial (Finset.range n) α (readGaussian leading e)
    (∀ top : Bool, ∀ z ∈ Metric.sphere (center top) (63/32),
      ‖p.eval z‖ ≤ 200*(termValue q e : ℝ)*((termValue J e : ℝ)+8)^2) →
    (∀ top : Bool, 1/8 ≤ ‖p.eval (center top)‖) →
    ∃ a ≤ n, ∃ c ≤ n,
      (∀ j < n, ‖center true-α j‖ ≠ radiusChoice n a ∧ ‖center false-α j‖ ≠ radiusChoice n c) ∧
      let b := findMark q J R (num a) (num c)
      termValue b e ≤ termValue (reportHeightDivisions R) e ∧
        naturalTerms.Holds (eligible q J R (num a) (num c) b) e := by
  intro n α center p upper lower
  obtain ⟨a, ha, c, hc, disjoint, b, hb, cost, top, bottom⟩ :=
    exists_passing_mark_of_disks q J R leading e hq upper lower
  exact ⟨a, ha, c, hc, disjoint,
    (read_find_mark_of_witness q J R (num a) (num c) e b hb ⟨top, bottom, cost⟩).2⟩

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalMarkSearch
