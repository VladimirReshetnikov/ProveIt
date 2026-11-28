import Lib.Weil.DualPair.GaloisLaw
import VacuumCoordinates

/-! Candidate integration of the fixed-line argument. Imports the current
module for its earlier helper lemmas. The existing map_omega_of_unit theorem
and the coset-reindexing lemma do not occur in this proof. This file is a port
draft and requires elaboration against the complete pinned GRH build. -/

noncomputable section

namespace New.Space.ScalesTranslations

open Matrix ComplexConjugate WeilData stdLattice Submodule Unitary Complex Space
open Heisenberg.IsVacuum

unseal finitePart

variable {E : Type} [Field E] [CMType E] [WeilData E] {n : Type} [Fintype n] [DecidableEq n]
    {s : n → ℤˣ} {V : Space E n s} {σ : ℂ →+* ℂ} {L : 𝒮 V →ₛₗ[σ] 𝒮 V}

/-- Fixed-line and origin-coordinate proof of the integral-unit law. -/
theorem map_omega_of_unit_by_coordinate {a : (Ô E)ˣ}
    (hL : V.ScalesTranslations σ a.val.val L) (g : Gf E n)
    {f : 𝒮 V} (hf : f ∈ V.finitePart) :
    L (V.ω (1, g) f) = multiplierRatio σ g • V.ω (1, g) (L f) := by
  classical
  obtain ⟨c, hc⟩ := hL.exists_map_vacElem_of_unit
  let ε := (V.dataInner V.vacElem).toLinearMap
  let z := V.ω (1, g) V.vacElem
  have hz : z ∈ V.finitePart := omega_mem_finitePart g vacElem_mem_finitePart
  have hεH (x : n → 𝔸f E) : ε (V.finHeisenbergOp x V.vacElem) =
      if x ∈ stdLattice E n then 1 else 0 := by
    change V.dataInner V.vacElem _ = _
    rw [← show conj (V.dataInner (V.finHeisenbergOp x V.vacElem) V.vacElem) =
              V.dataInner V.vacElem (V.finHeisenbergOp x V.vacElem) from conj_modelInner ..,
      V.dataInner_finHeisenbergOp_vacElem_vacElem]
    split <;> simp
  have hcoord : ε (L z) = c * σ (ε z) := by
    apply VacuumCoordinates.semilinear_coordinate_on_span
      (fun x : n → 𝔸f E ↦ V.finHeisenbergOp x V.vacElem) ε σ L c _ hz
    intro x
    have ha : a.val.val • x ∈ stdLattice E n ↔ x ∈ stdLattice E n := by
      refine ⟨fun h ↦ ?_, smul_mem_stdLattice a.val.2⟩
      simpa [smul_smul, ← Subring.coe_mul] using smul_mem_stdLattice a⁻¹.val.2 h
    rw [hL.map_finHeisenbergOp vacElem_mem_finitePart, hc, map_smul, map_smul, hεH, hεH, ha]
    split <;> simp
  have hfix (y : n → 𝔸f E) (hy : y ∈ stdLattice E n) :
      V.finHeisenbergOp (g.val.val *ᵥ y) (L z) = L z := by
    let w := a⁻¹.val.val • y
    have hw : w ∈ stdLattice E n := smul_mem_stdLattice a⁻¹.val.2 hy
    have hw' : a.val.val • (g.val.val *ᵥ w) = g.val.val *ᵥ y := by
      simp [w, mulVec_smul, smul_smul, ← Subring.coe_mul]
    rw [← hw', ← hL.map_finHeisenbergOp hz]
    change L (V.finHeisenbergOp (((1, g) : G E s).snd *ᵥ w) (V.ω (1, g) V.vacElem)) = _
    rw [← V.omega_finHeisenbergOp, finHeisenbergOp_vacElem hw]
  have hval : ε z = finMultiplier g / ‖finMultiplier g‖ ^ 2 := by
    change V.dataInner V.vacElem (V.ω (1, g) V.vacElem) = _
    rw [V.dataInner_vacElem_omega_vacElem]
    rw [show weilMultiplier ((1, g) : G E s) = finMultiplier g by simp [weilMultiplier, Fock.realMultiplier]]
    rw [← Complex.mul_conj']
    field_simp [finMultiplier_ne_zero]
  have hn : ε z ≠ 0 := by rw [hval]; exact div_ne_zero (finMultiplier_ne_zero g) (by positivity)
  have hratio : σ (ε z) = multiplierRatio σ g * ε z := by
    simpa only [hval] using map_finMultiplier_div_norm_sq σ g
  have h_vac : L (V.ω (1, g) V.vacElem) = multiplierRatio σ g • V.ω (1, g) (L V.vacElem) := by
    change L z = _
    rw [VacuumCoordinates.recover_on_line ε
      (exists_eq_smul_omega_vacElem (hL.map_mem hz) hfix) hn, hcoord, hratio, hc, map_smul]
    simp [mul_div_assoc, hn, smul_smul, mul_comm, mul_left_comm]
  induction hf using span_induction with
  | mem _ h_gen =>
    obtain ⟨x, rfl⟩ := h_gen
    rw [omega_finHeisenbergOp, hL.map_finHeisenbergOp
      (omega_mem_finitePart g vacElem_mem_finitePart), h_vac,
      hL.map_finHeisenbergOp vacElem_mem_finitePart, omega_finHeisenbergOp, map_smul, mulVec_smul]
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul r x _ hx => simp [hx, smul_comm (σ r)]

end New.Space.ScalesTranslations
