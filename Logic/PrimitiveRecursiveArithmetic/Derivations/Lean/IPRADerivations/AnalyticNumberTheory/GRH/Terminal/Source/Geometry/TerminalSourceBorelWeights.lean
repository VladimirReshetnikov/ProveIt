import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Geometry.TerminalSourceBorel
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.FiniteAlgebra.TerminalRecursiveSourceFamily
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Bordering.TerminalInterlacingReading
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Bordering.TerminalBorderingExponentReading

/-! # Source column weights and the actual interlacing branches -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceBorelWeights

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TerminalBorderingColumns (heightBound columnCount activeColour shorterHeights input_height_bound)
open TerminalBorderingReading (heightValue tallerCount wordDigit)
open TerminalBorderingWeights (colourWeightAt shorterColourWeightAt shorter_weight_balance)
open TerminalInterlacingReading (source_exponent_listed)
open TerminalBorderingExponentReading (borderExponent read_borderExponent)
open TerminalSourceBorel (columnWeight)
open TerminalRecursiveSourceFamily (SourceShape assignment value heightAtCode sourceProfile HeightWithin
  columnColour rowColour Branch branchWord branch_bound branch_admissible
  source_column_count source_height source_active_colour source_column_colour)
open StandardGaussianFiniteFolds (eval_numeral)

open scoped Fm BigOperators

set_option autoImplicit false
set_option maxHeartbeats 280000

noncomputable section

def sourceWeight (S : SourceShape) (H : PTm 0) : ℕ × ℕ →₀ ℕ :=
  columnWeight (fun j : Fin S.columns => columnColour S j.val) (fun j => heightAtCode H j.val)

theorem source_weight_at (S : SourceShape) (H : PTm 0) (q i : ℕ) :
    sourceWeight S H (q, i) =
      ∑ j ∈ Finset.range S.columns, if columnColour S j = q ∧ i < heightAtCode H j then 1 else 0 := by
  simp only [sourceWeight, columnWeight, Finsupp.finsetSum_apply, Finsupp.single_apply, Prod.mk.injEq]
  rw [Fin.sum_univ_eq_sum_range (fun j => ∑ a ∈ Finset.range (heightAtCode H j),
    if columnColour S j = q ∧ a = i then 1 else 0)]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : columnColour S j = q
  · simp [h, Finset.sum_ite_eq', Finset.mem_range]
  · simp [h]

theorem source_weight_read (S : SourceShape) (r : ℕ) (H : PTm 0) (q i : ℕ) :
    sourceWeight S H (q, i) = colourWeightAt (sourceProfile S r H) assignment q i := by
  unfold colourWeightAt
  have count : termValue (columnCount (sourceProfile S r H)) assignment = S.columns :=
    source_column_count S r H
  rw [count, source_weight_at]
  apply Finset.sum_congr rfl
  intro j _
  rw [source_column_colour, source_height]

theorem source_shorter_weight_read (S : SourceShape) (r : ℕ) (H w : PTm 0) (q i : ℕ) :
    sourceWeight S (shorterHeights (sourceProfile S r H) w) (q, i) =
      shorterColourWeightAt (sourceProfile S r H) w assignment q i := by
  unfold shorterColourWeightAt
  have count : termValue (columnCount (sourceProfile S r H)) assignment = S.columns :=
    source_column_count S r H
  rw [count, source_weight_at]
  apply Finset.sum_congr rfl
  intro j _
  rw [source_column_colour]
  rfl

theorem source_active_weight_read (S : SourceShape) (r : ℕ) (H : PTm 0) (i : ℕ) :
    sourceWeight S H (rowColour S r, i) = tallerCount (sourceProfile S r H) assignment i := by
  rw [source_weight_read S r H]
  unfold tallerCount colourWeightAt
  rw [show termValue (activeColour (sourceProfile S r H)) assignment = rowColour S r from
    source_active_colour S r H]

/-- Every source interlacing exponent has a branch in the exact retained
list whose shortened profiles have the source weight required by descent. -/
theorem source_branch_weight (S : SourceShape) (r : ℕ) (H : PTm 0)
    (horizon : HeightWithin S H) (γ : ℕ →₀ ℕ)
    (interlaces : ∀ i : ℕ, γ i ≤ sourceWeight S H (rowColour S r, i) -
      sourceWeight S H (rowColour S r, i + 1)) :
    let p := sourceProfile S r H
    ∃ b : Branch p, borderExponent p (branchWord p b) assignment = γ ∧
      sourceWeight S H = γ.mapDomain (fun i : ℕ => (rowColour S r, i)) +
        sourceWeight S (shorterHeights p (branchWord p b)) := by
  let p := sourceProfile S r H
  have full : ∀ j < value (columnCount p), heightValue p assignment j ≤ value (heightBound p) := by
    intro j hj
    have top : value (heightBound p) = S.horizon := by
      have proj : ([] : List (Fm PTm 0)) ⊢[PRAAx] heightBound p ≐ num S.horizon :=
        input_height_bound _ _ _ _ _
      exact (StandardArithmetic.eval_eq assignment proj).trans (eval_numeral _ _)
    rw [source_height, top]
    rw [source_column_count] at hj
    exact horizon ⟨j, hj⟩
  have choices (i : ℕ) : γ i ≤ tallerCount p assignment i - tallerCount p assignment (i + 1) := by
    rw [← source_active_weight_read S r H i, ← source_active_weight_read S r H (i + 1)]
    exact interlaces i
  obtain ⟨b, codes⟩ := source_exponent_listed p assignment γ full choices
  let w := branchWord p b
  have same (i : ℕ) : wordDigit p w assignment i = γ i := codes i
  refine ⟨b, Finsupp.ext (fun i => (read_borderExponent p w assignment
    (branch_bound p b) (branch_admissible p b) i).trans (same i)), ?_⟩
  ext h
  rcases h with ⟨q, i⟩
  have balance := shorter_weight_balance p w assignment (branch_bound p b) (branch_admissible p b) q i
  rw [← source_weight_read S r H q i, ← source_shorter_weight_read S r H w q i,
    show termValue (activeColour p) assignment = rowColour S r from source_active_colour S r H, same] at balance
  simp only [Finsupp.add_apply]
  by_cases hq : q = rowColour S r
  · subst q
    rw [Finsupp.mapDomain_apply (fun _ _ eq => congrArg Prod.snd eq)]
    simpa using balance
  · rw [Finsupp.mapDomain_notin_range _ _ (by
      rintro ⟨a, ha⟩
      exact hq (congrArg Prod.fst ha).symm)]
    simpa [hq] using balance

end

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceBorelWeights
