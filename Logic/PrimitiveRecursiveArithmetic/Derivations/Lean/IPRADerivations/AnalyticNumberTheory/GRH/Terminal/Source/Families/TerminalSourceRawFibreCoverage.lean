import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Families.TerminalSourceRawFibreMarking

/-!
# Object guards for the raw-order marking

Coverage says that every live global row in an emitted word has a
representative in the original diagram column's fibre. Under this
premise, the entire PR marking has the diagram's row-validity guard
and its selected columns read back the emitted words.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceRawFibreCoverage

open_ipra exports
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (entriesEqual)
open TerminalFillingDiagramGrid (markedRowsValid)
open TerminalFillingDiagramRows (diagramRowValid)
open TerminalFillingMinorAction (selectionIn)
open TerminalFillingProductAction (height dimension subst_height subst_dimension)
open TerminalFillingMarkedPairedRows (markedSourceRows subst_markedSourceRows)
open TerminalSourceRawFibreMarking (fibreRepresentative subst_fibreRepresentative rawFibreMarking subst_rawFibreMarking
  raw_fibre_marking_slot raw_fibre_marked_global_row)

open scoped Fm

set_option autoImplicit false
set_option maxHeartbeats 350000

variable {n : ℕ} {Γ : List (Fm PTm n)}

def fibreColumnCoverage (A U R : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift (height A)) ⟶
    fibreRepresentative (Syn.shift U) (Syn.shift (dimension A)) (entry (Syn.shift R) (var 0)))

def fibreWordCoverage (D U R d : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift d) ⟶
    fibreColumnCoverage (entry (Syn.shift D) (var 0)) (entry (Syn.shift U) (var 0)) (entry (Syn.shift R) (var 0)))

/-- Every live raw row has an ordinal in the original fibre. -/
def rawFibreCoverage (D U F d : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift (length F)) ⟶
    fibreWordCoverage (Syn.shift D) (Syn.shift U) (entry (Syn.shift F) (var 0)) (Syn.shift d))

ipra_subst fibreColumnCoverage [subst_up_shift', subst_lt, subst_height, subst_dimension, subst_entry, subst_fibreRepresentative]
ipra_subst fibreWordCoverage [subst_up_shift', subst_lt, subst_entry, subst_fibreColumnCoverage]
ipra_subst rawFibreCoverage [subst_up_shift', subst_lt, subst_length, subst_entry, subst_fibreWordCoverage]

theorem raw_fibre_coverage_at (D U F d i j a : PTm n) (cover : Γ ⊢[PRAAx] rawFibreCoverage D U F d)
    (hi : Γ ⊢[PRAAx] lt i (length F)) (hj : Γ ⊢[PRAAx] lt j d)
    (ha : Γ ⊢[PRAAx] lt a (height (entry D j))) :
    Γ ⊢[PRAAx] fibreRepresentative (entry U j) (dimension (entry D j)) (entry (entry (entry F i) j) a) := by
  unfold rawFibreCoverage at cover
  have word : Γ ⊢[PRAAx] fibreWordCoverage D U (entry F i) d :=
    .impE (by ipra_simpa_inst [Fm.subst_imp, subst_lt, subst_fibreWordCoverage, subst_entry] using cover.allE i) hi
  unfold fibreWordCoverage at word
  have col : Γ ⊢[PRAAx] fibreColumnCoverage (entry D j) (entry U j) (entry (entry F i) j) :=
    .impE (by ipra_simpa_inst [Fm.subst_imp, subst_lt, subst_fibreColumnCoverage, subst_entry] using word.allE j) hj
  unfold fibreColumnCoverage at col
  exact .impE (by ipra_simpa_inst [Fm.subst_imp, subst_lt, subst_fibreRepresentative, subst_entry] using col.allE a) ha

/-- The whole PR marking passes the existing diagram row guard when
the raw words have fibre representatives. -/
theorem raw_fibre_marking_valid (D U F d : PTm n) (cover : Γ ⊢[PRAAx] rawFibreCoverage D U F d) :
    Γ ⊢[PRAAx] markedRowsValid D (rawFibreMarking D U F d) d (length F) := by
  unfold markedRowsValid diagramRowValid selectionIn
  refine .allI (.impI (.allI (.impI (.allI (.impI ?_)))))
  let D' := Syn.shift (Syn.shift (Syn.shift D))
  let U' := Syn.shift (Syn.shift (Syn.shift U))
  let F' := Syn.shift (Syn.shift (Syn.shift F))
  let d' := Syn.shift (Syn.shift (Syn.shift d))
  let i : PTm (n+3) := var 2
  let j : PTm (n+3) := var 1
  let a : PTm (n+3) := var 0
  let Δ := lt a (height (entry D' j)) :: lt j d' :: lt i (length F') ::
    ((Γ.map Fm.shift).map Fm.shift).map Fm.shift
  have Γeq : Δ =
      lt a (Syn.shift (height (entry (Syn.shift (Syn.shift D)) (var 0)))) ::
        (lt (var 0) (Syn.shift (Syn.shift d)) ::
          (lt (var 0) (Syn.shift (length F)) :: Γ.map Fm.shift).map Fm.shift).map Fm.shift := by
    simp only [Δ, D', F', d', i, j, a, List.map_cons, Fm.shift, Syn.shift, subst_length, subst_lt, subst_height,
      subst_entry, Syn.subst_var]
    rfl
  have lowered : Δ ⊢[PRAAx] rawFibreCoverage D' U' F' d' := by
    have h : Δ ⊢[PRAAx] (rawFibreCoverage D U F d).shift.shift.shift := by
      rw [Γeq]
      exact cover.shift.wk.shift.wk.shift.wk
    simpa only [D', U', F', d', Fm.shift, Syn.shift, subst_rawFibreCoverage] using h
  have rep := raw_fibre_coverage_at (Γ := Δ) D' U' F' d' i j a lowered Prf.hyp0.wk.wk Prf.hyp0.wk Prf.hyp0
  have mark := raw_fibre_marking_slot (Γ := Δ) D' U' F' d' i j a Prf.hyp0.wk.wk Prf.hyp0.wk Prf.hyp0 rep
  rw [← Γeq]
  simp only [Syn.shift, subst_dimension, subst_entry, Syn.subst_var, subst_rawFibreMarking]
  exact mark.andE₁

/-- The marking's global row word and the raw global row word are
entrywise equal over exactly the source column's live height. -/
theorem raw_fibre_marked_entries_equal (D U F d i j : PTm n)
    (cover : Γ ⊢[PRAAx] rawFibreCoverage D U F d)
    (hi : Γ ⊢[PRAAx] lt i (length F)) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] entriesEqual (entry (markedSourceRows D (rawFibreMarking D U F d) U d i) j)
      (entry (entry F i) j) (height (entry D j)) := by
  unfold entriesEqual
  refine .allI (.impI ?_)
  let D' := Syn.shift D
  let U' := Syn.shift U
  let F' := Syn.shift F
  let d' := Syn.shift d
  let i' := Syn.shift i
  let j' := Syn.shift j
  let a : PTm (n+1) := var 0
  let Δ := lt a (Syn.shift (height (entry D j))) :: Γ.map Fm.shift
  have lowered : Δ ⊢[PRAAx] rawFibreCoverage D' U' F' d' := by
    have h : Δ ⊢[PRAAx] (rawFibreCoverage D U F d).shift := cover.shift.wk
    simpa only [D', U', F', d', Fm.shift, Syn.shift, subst_rawFibreCoverage] using h
  have hi' : Δ ⊢[PRAAx] lt i' (length F') := by
    have h : Δ ⊢[PRAAx] (lt i (length F)).shift := hi.shift.wk
    simpa only [F', i', Fm.shift, Syn.shift, subst_lt, subst_length] using h
  have hj' : Δ ⊢[PRAAx] lt j' d' := (Order.shift_lt hj).wk
  have ha' : Δ ⊢[PRAAx] lt a (height (entry D' j')) := by
    have h : Δ ⊢[PRAAx] lt a (Syn.shift (height (entry D j))) := Prf.hyp0
    simpa only [D', j', Syn.shift, subst_height, subst_entry] using h
  have rep := raw_fibre_coverage_at D' U' F' d' i' j' a lowered hi' hj' ha'
  simpa only [Δ, D', U', F', d', i', j', a, Syn.shift, subst_entry, subst_rawFibreMarking, subst_markedSourceRows] using
    raw_fibre_marked_global_row D' U' F' d' i' j' a hi' hj' ha' rep

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceRawFibreCoverage
