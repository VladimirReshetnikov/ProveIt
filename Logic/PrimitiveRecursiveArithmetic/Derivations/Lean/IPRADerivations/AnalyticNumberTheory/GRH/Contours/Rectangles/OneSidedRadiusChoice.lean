import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.OneSidedSelectedLeftBound

/-!
# Finite rational disk radii for the split contour polynomial

There is one more candidate radius than there are indexed roots. The
candidate interval and both integers of each radius are those used
to compare squared root distances in the finite selection.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedRadiusChoice

open Metric Set
open scoped BigOperators Interval
open OneSidedLocalMajorant OneSidedSelectedLeftBound OneSidedLeftMesh OneSidedSplitPolynomial

/-- Candidate (i) for a disk with at most (n) root distances to avoid. -/
noncomputable def radiusChoice (n i : ℕ) : ℝ :=
  ((615*(n+2)+i+1 : ℕ) : ℝ)/((320*(n+2) : ℕ) : ℝ)

private theorem radius_injective (n : ℕ) : Function.Injective (radiusChoice n) := by
  intro i j h
  have hn : 0 < ((320*(n+2) : ℕ) : ℝ) := by positivity
  unfold radiusChoice at h
  have he := (div_left_inj' hn.ne').1 h
  push_cast at he
  exact_mod_cast (show (i : ℝ) = j by linarith)

theorem radius_between {n i : ℕ} (hi : i ≤ n) :
    123/64 < radiusChoice n i ∧ radiusChoice n i < 77/40 := by
  have hn : 0 < ((320*(n+2) : ℕ) : ℝ) := by positivity
  have hi' : (i : ℝ) ≤ n := by exact_mod_cast hi
  unfold radiusChoice
  constructor
  · apply (lt_div_iff₀ hn).2
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) i]
  · apply (div_lt_iff₀ hn).2
    push_cast
    linarith

/-- Among the computed candidates there is a radius avoiding all supplied roots. -/
theorem exists_radius {ι : Type*} (s : Finset ι) (α : ι → ℂ) (c : ℂ) :
    ∃ i ≤ s.card, ∀ j ∈ s, ‖c-α j‖ ≠ radiusChoice s.card i := by
  classical
  let bad := s.image (fun j => ‖c-α j‖)
  let options := (Finset.range (s.card+1)).image (radiusChoice s.card)
  have hcard : bad.card < options.card := by
    have hb : bad.card ≤ s.card := Finset.card_image_le
    have ho : options.card = s.card+1 := by
      change ((Finset.range (s.card+1)).image (radiusChoice s.card)).card = s.card+1
      rw [Finset.card_image_of_injective _ (radius_injective s.card),Finset.card_range]
    omega
  obtain ⟨r,hr,hbad⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.1 hr
  refine ⟨i,Nat.le_of_lt_succ (Finset.mem_range.1 hi),?_⟩
  intro j hj he
  exact hbad (Finset.mem_image.2 ⟨j,hj,he⟩)

/-- Select the safe rational radius and take the corresponding finite root sublist. -/
theorem exists_root_partition {ι : Type*} (s : Finset ι) (α : ι → ℂ) (c : ℂ) :
    ∃ i ≤ s.card, ∃ picked : Finset ι, picked ⊆ s ∧
      (∀ j ∈ picked, ‖c-α j‖ < radiusChoice s.card i) ∧
      (∀ j ∈ s, j ∉ picked → radiusChoice s.card i < ‖c-α j‖) := by
  classical
  obtain ⟨i,hi,hsafe⟩ := exists_radius s α c
  let picked := s.filter (fun j => ‖c-α j‖ < radiusChoice s.card i)
  refine ⟨i,hi,picked,Finset.filter_subset _ _,fun _ h => (Finset.mem_filter.1 h).2,?_⟩
  intro j hj hnot
  have hle := le_of_not_gt (fun h => hnot (Finset.mem_filter.2 ⟨hj,h⟩))
  exact hle.lt_of_ne (hsafe j hj).symm

/-- The mesh bound for the actual weighted left integrals uses only the original
disk bounds and the explicit split root list. The radii and root partitions are
obtained from the finite comparison above. -/
theorem select_weighted_phi_from_disks {ι β : Type*} [DecidableEq ι]
    (s : Finset ι) (bins : Finset β) (α : ι → ℂ) (leading δ : ℂ)
    (q J Y : ℕ) (hq : 0 < q) (hδ : ‖δ‖ ≤ 1)
    (bottom weight : β → ℝ) (index : β → ℕ) (center : β → ℂ)
    (hw : ∀ b ∈ bins, 0 ≤ weight b)
    (hcre : ∀ b ∈ bins, (center b).re = 2)
    (hcim : ∀ b ∈ bins, (center b).im = bottom b+1/2)
    (hbound : ∀ b ∈ bins, ∀ z ∈ sphere (center b) (63/32),
      ‖(splitPolynomial s α leading).eval z‖ ≤ 200*(q : ℝ)*(index b+8)^2)
    (hcenter : ∀ b ∈ bins, (1/8 : ℝ) ≤ ‖(splitPolynomial s α leading).eval (center b)‖) :
    let N := meshDivisions s.card J Y
    ∃ i ≤ N, (∀ j ∈ s, safetyRadius s.card < |abscissa N i-(α j).re|) ∧
      (∑ b ∈ bins, weight b*(∫ t in bottom b..(bottom b+1),
        ‖phi s α leading δ ⟨abscissa N i,t⟩‖)) ≤
          2800*(∑ b ∈ bins, weight b*Real.log (1600*(q : ℝ)*(index b+8)^2)) := by
  classical
  have hex b := exists_root_partition s α (center b)
  choose i hi picked hsub hinside houtside using hex
  let R := fun b => radiusChoice s.card (i b)
  have hb (b : β) := radius_between (hi b)
  exact select_weighted_phi_bound s bins picked α leading δ q J Y hq hδ bottom weight index R center hw
    (fun b _ => (hb b).1) (fun b _ => (hb b).2) (fun b _ => hsub b)
    (fun b _ j hj => (hinside b j hj).le) (fun b _ j hj h => (houtside b j hj h).le)
    hcre hcim hbound hcenter

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedRadiusChoice
