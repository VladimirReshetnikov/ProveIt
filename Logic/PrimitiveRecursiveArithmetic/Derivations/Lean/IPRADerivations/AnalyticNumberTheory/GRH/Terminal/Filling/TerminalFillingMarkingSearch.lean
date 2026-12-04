import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingSearchProgram

/-!
# A bounded search for a certified diagram marking

The outer search tests a proposed marking and its row count. It
requires the original row-validity predicate and success of the
inner search for the integral witnesses. The returned data are
the marking and count. The associated witnesses are the actual
inner search results for that pair.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingMarkingSearch

open_ipra
open LeanProofs.IPRA.Foundations
open BoundedSyntax (BFm formula bit bit_subst bounded_reflection)
open BoundedPairSearch (limit subst_limit)
open TerminalDiagramRadix (diagramRadix markedRowsValidSyntax formula_markedRowsValid)
open LeanProofs.IPRA.Analysis.GaussianRationalRowElimination (shape)
open TerminalFillingDiagramGrid
  (markedRowsValid subst_markedRowsValid markedFullRank valueRankIdentity diagram_value_rows_rank)
open TerminalFillingProductAction (fillingValid)
open TerminalFillingSearchProgram
  (diagramInverseSearchBound subst_diagramInverseSearchBound
    diagramExpansionSearchBound subst_diagramExpansionSearchBound
    diagramSearchWithComputedBounds subst_diagramSearchWithComputedBounds)
open TerminalIntegralCertificateSearch (diagram_search_accepted)
open TerminalIntegralCoefficientCertificate (diagramCertificateBit diagram_marked_rank)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The inner search limit, computed from this marking and count. -/
def certificateLimit (D P d count : PTm n) : PTm n :=
  limit (diagramInverseSearchBound D P d count) (diagramExpansionSearchBound D P d count)

ipra_subst certificateLimit [subst_limit,subst_diagramInverseSearchBound,subst_diagramExpansionSearchBound]

private def markingSyntax : BFm 4 :=
  .and (markedRowsValidSyntax (var 2) (var 0) (var 3) (var 1))
    (.lt (diagramSearchWithComputedBounds (var 2) (var 0) (var 3) (var 1))
      (certificateLimit (var 2) (var 0) (var 3) (var 1)))

private def markingBit (D P d count : PTm n) : PTm n :=
  bit markingSyntax ![P,count,D,d]

ipra_subst markingBit [bit_subst]

private theorem marking_reflect (D P d count : PTm n) : Γ ⊢[PRAAx]
    Fm.iff (markingBit D P d count ≐ one)
      (markedRowsValid D P d count ⋏ lt (diagramSearchWithComputedBounds D P d count)
        (certificateLimit D P d count)) := by
  have checked := bounded_reflection (Γ := Γ) markingSyntax ![P,count,D,d]
  have arg : (![P,count,D,d] : Fin 4 → PTm n) 3 = d := rfl
  simpa only [markingBit,markingSyntax,formula,formula_markedRowsValid,BFm.lt,BFm.le,lt,le,
    Fm.subst_and,Fm.subst_eq,subst_markedRowsValid,subst_diagramSearchWithComputedBounds,
    subst_certificateLimit,PTm.subst_monus,ConciseIPRA.PTm.subst_zero,ConciseIPRA.PTm.subst_succ,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,
    Matrix.tail_cons,arg] using checked

private def candidateTest : PTm 3 :=
  markingBit (fstT (var 2)) (var 0) (sndT (var 2)) (var 1)

private theorem candidate_at (D P d count : PTm n) : Γ ⊢[PRAAx]
    inst3 candidateTest P count (pairT D d) ≐ markingBit D P d count := by
  simp only [candidateTest,inst3,subst_markingBit,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  ipra_congr (markingBit (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [fst_pair D d,.eqRefl P,snd_pair D d,.eqRefl count]

/-- The first marked pair within the bounds that passes, or the outer limit on failure. -/
def markingSearch (D d codeBound countBound : PTm n) : PTm n :=
  BoundedPairSearch.search candidateTest codeBound countBound (pairT D d)

ipra_subst markingSearch [BoundedPairSearch.subst_search,subst_pairT]

/-- There is a bounded marking and count that pass the literal candidate test. -/
def boundedMarkingExists (D d A C : PTm n) : Fm PTm n :=
  BoundedPairSearch.pairExists candidateTest A C (pairT D d)

/-- An in-range valid marking with successful inner search makes the outer search succeed. -/
theorem marking_search_of_witness (D P d count A C : PTm n)
    (hP : Γ ⊢[PRAAx] lt P A) (hcount : Γ ⊢[PRAAx] lt count C)
    (valid : Γ ⊢[PRAAx] markedRowsValid D P d count)
    (pass : Γ ⊢[PRAAx] lt (diagramSearchWithComputedBounds D P d count) (certificateLimit D P d count)) :
    Γ ⊢[PRAAx] lt (markingSearch D d A C) (limit A C) :=
  BoundedPairSearch.search_of_witness candidateTest A C (pairT D d) P count hP hcount
    ((candidate_at D P d count).eqTrans ((marking_reflect D P d count).iffMpr (valid.andI pass)))

/-- The outer search succeeds exactly when there is a passing bounded pair. -/
theorem marking_search_success_iff (D d A C : PTm n) : Γ ⊢[PRAAx]
    Fm.iff (lt (markingSearch D d A C) (limit A C)) (boundedMarkingExists D d A C) :=
  BoundedPairSearch.success_iff candidateTest A C (pairT D d)

/-- The outer limit is returned exactly when no bounded marking passes. -/
theorem marking_search_failure_iff (D d A C : PTm n) : Γ ⊢[PRAAx]
    Fm.iff (markingSearch D d A C ≐ limit A C) (neg (boundedMarkingExists D d A C)) :=
  BoundedPairSearch.failure_iff candidateTest A C (pairT D d)

/-- Read the marking and the actual signed witnesses returned by the two searches. -/
theorem marking_search_certificate (D d A C : PTm n)
    (hs : Γ ⊢[PRAAx] lt (markingSearch D d A C) (limit A C)) :
    let p := markingSearch D d A C
    let P := fstT p
    let count := sndT p
    let w := diagramSearchWithComputedBounds D P d count
    Γ ⊢[PRAAx] lt P A ⋏ (lt count C ⋏ (markedRowsValid D P d count ⋏
      diagramCertificateBit D P (diagramRadix D d) d count (fstT w) (sndT w) ≐ one)) := by
  let p := markingSearch D d A C
  let P := fstT p
  let count := sndT p
  have chosen := BoundedPairSearch.search_accepted candidateTest A C (pairT D d) hs
  have passed := (marking_reflect D P d count).iffMp
    ((candidate_at D P d count).eqSymm.eqTrans chosen.andE₂.andE₂)
  have cert := (diagram_search_accepted D P (diagramRadix D d) d count
    (diagramInverseSearchBound D P d count) (diagramExpansionSearchBound D P d count) passed.andE₂).andE₂.andE₂
  exact chosen.andE₁.andI (chosen.andE₂.andE₁.andI (passed.andE₁.andI cert))

/-- Successful outer search supplies the original valid marking and full rank. -/
theorem marking_search_full_rank (D d A C : PTm n)
    (hs : Γ ⊢[PRAAx] lt (markingSearch D d A C) (limit A C)) :
    let p := markingSearch D d A C
    let P := fstT p
    let count := sndT p
    Γ ⊢[PRAAx] markedRowsValid D P d count ⋏ markedFullRank D P (diagramRadix D d) d count := by
  have cert := (marking_search_certificate D d A C hs).andE₂.andE₂
  exact cert.andE₁.andI (diagram_marked_rank _ _ _ _ _ _ _ cert.andE₂)

/-- The chosen marking supplies the original value-row rank comparison. -/
theorem marking_search_value_rank (D d A C X columns : PTm n)
    (hs : Γ ⊢[PRAAx] lt (markingSearch D d A C) (limit A C))
    (hv : Γ ⊢[PRAAx] fillingValid D d)
    (hx : Γ ⊢[PRAAx] shape X (sndT (markingSearch D d A C)) columns) :
    let p := markingSearch D d A C
    Γ ⊢[PRAAx] valueRankIdentity D (fstT p) (diagramRadix D d) d (sndT p) X columns := by
  have h := marking_search_full_rank D d A C hs
  exact diagram_value_rows_rank _ _ _ _ _ _ _ hv h.andE₁ h.andE₂ hx

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingMarkingSearch
