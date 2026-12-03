import New.Determinant.Chain.LatticeColumnPhase

/-!
# Signed index transport under a common scalar

A scalar that is integral at the marked place keeps the same carrying
matrix. A prescribed prime-power gain changes the local condition by
the corresponding power of the prime before this test.
-/

noncomputable section

namespace New

open Matrix Finset

namespace PrimePadicIso

/-- A common integral scalar preserves the carrying certificate with
the same matrix and the same allowed loss at the original place. -/
theorem Carries.uniform_smul_of_norm_le_one {ι : PrimePadicIso} {S W : Type}
    [Fintype S] [DecidableEq S] [AddCommGroup W] [Module ℂ W] {U : Matrix S S ι.integers}
    {y : S → W} {M : Submodule ι.integers W} {a : ℝ} (h : ι.Carries U y M a) (v : ℂ)
    (hv : ‖ι.iso v‖ ≤ 1) : ι.Carries U (fun j => v • y j) M a := by
  let w : ι.integers := ⟨v, by
    change ‖ι.place.ιₚ v‖ ≤ 1
    rwa [ι.norm_place]⟩
  refine ⟨h.le_norm_det, fun i => ?_⟩
  have hSum : (∑ j, U i j • (v • y j)) = w • ∑ j, U i j • y j := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (U i j : ℂ) • (v • y j) = v • ((U i j : ℂ) • y j)
    exact smul_comm _ _ _
  rw [hSum]
  exact M.smul_mem w (h.sum_smul_mem i)

end PrimePadicIso

namespace TwistedLattice

/-- The literal signed index for a family after common rescaling. A
prime-by-prime shift of the gain is valid if the scalar divided by the
prescribed prime power remains integral at every marked place. -/
theorem IndexLe.uniform_smul_with_gain {V T J : Type}
    [AddCommGroup V] [Module ℂ V] [One T] [Fintype J] [DecidableEq J]
    {L : TwistedLattice V T} {y : J → V} {δ : ℝ} {k : ℕ → ℤ}
    (h : L.IndexLe y δ k) (v : ℂ) (e : ℕ → ℤ)
    (hv : ∀ ι : PrimePadicIso,
      ‖ι.iso ((((ι.prime : ℕ) : ℂ) ^ (-e ι.prime)) * v)‖ ≤ 1) :
    L.IndexLe (fun j => v • y j) δ (k + e) := by
  obtain ⟨a, ha, hBudget, hCarries⟩ := h
  refine ⟨a, ha, hBudget, fun ι => ?_⟩
  obtain ⟨U, hU⟩ := hCarries ι
  let p : ℂ := (ι.prime : ℕ)
  have hp : p ≠ 0 := by
    change ((ι.prime : ℕ) : ℂ) ≠ 0
    exact_mod_cast ι.prime.prop.ne_zero
  let w : ℂ := p ^ (-e ι.prime)
  have hOld := hU.uniform_smul_of_norm_le_one (w*v) (hv ι)
  refine ⟨U, hOld.le_norm_det, fun i => ?_⟩
  have hShift (z : V) : z ∈ L.scaledIntegralVectors ι ((k + e) ι.prime) ↔
      w • z ∈ L.scaledIntegralVectors ι (k ι.prime) := by
    simp only [mem_scaledIntegralVectors, Pi.add_apply, w, p, smul_smul,
      ← zpow_add₀ hp, neg_add]
  refine (hShift _).mpr ?_
  have hSum : w • (∑ j, U i j • (v • y j)) = ∑ j, U i j • ((w*v) • y j) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change w • ((U i j : ℂ) • (v • y j)) = (U i j : ℂ) • ((w*v) • y j)
    calc
      _ = (U i j : ℂ) • (w • (v • y j)) := smul_comm _ _ _
      _ = _ := by simp only [smul_smul]
  rw [hSum]
  exact hOld.sum_smul_mem i

end TwistedLattice

end New

end
