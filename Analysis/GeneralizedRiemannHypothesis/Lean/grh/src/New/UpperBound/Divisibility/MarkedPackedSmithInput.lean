import New.UpperBound.Divisibility.MarkedEdgeSmithProjection
import New.UpperBound.Divisibility.MarkedPadicLocalDegree
import New.UpperBound.Divisibility.PadicResiduePrescribedDigits
import New.UpperBound.Divisibility.PadicSmithBasisWord

/-! The original marked coordinate projection has a finite presentation in the prescribed basis. -/

noncomputable section

namespace New

open Finset Matrix Padic Polynomial NumberField IntermediateField Module
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 650000

/-- Pack the original restriction exponents, with the projection
coordinate changing fastest. The cost fixes a common digit base. -/
def smithExponentWord {m : ℕ} (e : ℕ) (E : Fin m → ℕ) : ℕ :=
  Nat.ofDigits (e+2) (List.ofFn E)

theorem smith_exponent_word_digit {m : ℕ} (e : ℕ) (E : Fin m → ℕ)
    (budget : (∑ j, E j) ≤ e) (i : Fin m) :
    (smithExponentWord e E / (e+2)^i.val) % (e+2) = E i := by
  have digitBound : ∀ x ∈ List.ofFn E, x < e+2 := by
    intro x hx
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
    exact ((single_le_sum (f := E) (fun k _ => Nat.zero_le (E k)) (mem_univ j)).trans budget).trans_lt (by omega)
  have live : i.val < (List.ofFn E).length := by simpa only [List.length_ofFn] using i.isLt
  unfold smithExponentWord
  rw [Nat.ofDigits_div_pow_eq_ofDigits_drop _ (by omega : 0 < e+2) _ digitBound,
    List.drop_eq_getElem_cons live, Nat.ofDigits_cons, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (digitBound _ (List.getElem_mem live)), List.getElem_ofFn]

/-- The monic digits of the prescribed native presentation give the
actual relation of its generator in the original prime-power quotient. -/
theorem padic_digit_smith_root_eval {p : ℕ} [Fact p.Prime]
    (L : IntermediateField ℚ_[p] (PadicAlgCl p)) (d W h : ℕ)
    (presentation : IsAdjoinRootMonic (integralClosure ℤ_[p] L)
      (padicDigitMonicPolynomial (p := p) d W)) :
    let Q := Ideal.Quotient.mk (padicResidueIdeal L h)
    (Polynomial.X^d + ∑ i ∈ Finset.range d,
      monomial i (((W / p^i) % p : ℕ) : ZMod (p^h))).eval₂
        (padicResidueQuotientScalar L h) (Q presentation.root) = 0 := by
  simpa only [padic_digit_monic_mod_prime_power] using padicMonicRoot_eval L presentation h

namespace Data

variable {P : Parameters} {D : Data P} {p : ℕ} [Fact p.Prime] [PadicPlace p]
  {Λ : Finset (FinPlace D.E)} {l : FinPlace D.E}

/-- A finite selected source matrix and its Smith coordinate basis
live in the original marked local presentation of the prescribed
prime-field polynomial. The precision is one beyond the original cost. -/
theorem IsMarked.exists_source_packed_smith_basis (mark : D.IsMarked Λ) (hl : l ∈ Λ)
    {m : ℕ} (A : Matrix (Fin m) (Fin m) embValRing)
    (hField : ∀ i j, (A i j : ℂ) ∈ normalClosure ℚ D.E ℂ)
    (e : ℕ) (detBound : A.det ∣ (p : embValRing)^e)
    (u : (ZMod D.q₁)ˣ) (hu : (u : ZMod D.q₁) = -(p : ZMod D.q₁)) (W : ℕ)
    (irred : Irreducible (Polynomial.X^(orderOf u) + ∑ i ∈ Finset.range (orderOf u),
      monomial i (((W / p^i) % p : ℕ) : ZMod p))) :
    let d := orderOf u
    let F := padicDigitMonicPolynomial (p := p) d W
    ∃ σ : D.E →+* PadicAlgCl p, placeOfEmb σ = l ∧
      let L := adjoin ℚ_[p] (Set.range σ)
      let O := integralClosure ℤ_[p] L
      ∃ (B : Matrix (Fin m) (Fin m) O),
        (∀ i j, padicIntegralClosureMap L (B i j) = ιₚ (A i j : ℂ)) ∧
        ∃ (g : (Matrix (Fin m) (Fin m) O)ˣ) (E : Fin m → ℕ), (∑ j, E j) ≤ e ∧
          (∀ x : Fin m → O, x ∈ B.mulVecLin.range ↔
            ∀ j, (p : O)^(E j) ∣ (g⁻¹.val *ᵥ x) j) ∧
          Nonempty (IsAdjoinRootMonic O F) := by
  classical
  let d := orderOf u
  let F := padicDigitMonicPolynomial (p := p) d W
  obtain ⟨σ, hσ, B, reads, g, E, budget, projection⟩ :=
    mark.exists_source_smith_projection hl A hField e detBound
  let L := adjoin ℚ_[p] (Set.range σ)
  obtain ⟨_, u', hu', rank⟩ := mark.localDegree_eq_conductorOrder hl σ hσ
  have dRank : finrank ℚ_[p] L = d := rank.trans (congrArg orderOf (Units.ext (hu'.trans hu.symm)))
  have irred' : Irreducible (Polynomial.X^(finrank ℚ_[p] L) +
      ∑ i ∈ Finset.range (finrank ℚ_[p] L), monomial i (((W / p^i) % p : ℕ) : ZMod p)) := by
    rw [dRank]
    exact irred
  obtain ⟨presentation₀⟩ := mark.padicDigitMonicPresentation hl σ hσ W irred'
  have presentation : IsAdjoinRootMonic (integralClosure ℤ_[p] L)
      (padicDigitMonicPolynomial (p := p) (finrank ℚ_[p] L) W) := presentation₀
  rw [dRank] at presentation
  exact ⟨σ, hσ, B, reads, g, E, budget, projection, ⟨presentation⟩⟩

end Data

end New

end
