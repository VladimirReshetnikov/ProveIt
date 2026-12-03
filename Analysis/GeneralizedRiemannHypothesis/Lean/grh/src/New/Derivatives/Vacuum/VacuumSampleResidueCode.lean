import New.Derivatives.Vacuum.VacuumSampleIntegralField
import New.Derivatives.FormalGroup.FiniteJetResidueTableCode

/-!
# A finite coefficient word for the exact integral vacuum samples

In the integral basis of the marked local field, the finite adelic
sample values occupy a table of base-ring residues. Its entries can be
packed and read by natural quotient and remainder, using the same
basis and precision as the residue multiplication table.
-/

noncomputable section

namespace New

open Padic Module

variable {p m : ℕ} [Fact p.Prime] (L : IntermediateField ℚ_[p] (PadicAlgCl p))
  [Module.Finite ℚ_[p] L]

private def vacuumSampleResidueDigits (h : ℕ) (a : Fin m → integralClosure ℤ_[p] L) : List ℕ :=
  let D := finrank ℚ_[p] L
  List.ofFn fun k : Fin (m*D) =>
    let t := finProdFinEquiv.symm k
    (padicResidueCoordinates L h (a t.1) t.2).val

private theorem vacuumSampleResidueDigits_lt (h : ℕ) (a : Fin m → integralClosure ℤ_[p] L) :
    ∀ b ∈ vacuumSampleResidueDigits L h a, b < p^h := by
  have : NeZero (p^h) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  intro b hb
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
  exact ZMod.val_lt _

/-- Pack the integral coordinates of every sample in row-major order. -/
def vacuumSampleResidueWord (h : ℕ) (a : Fin m → integralClosure ℤ_[p] L) : ℕ :=
  Nat.ofDigits (p^h) (vacuumSampleResidueDigits L h a)

/-- The sample code uses at most `m * D` base-ring digits when the
extension degree is at most `D`. -/
theorem vacuumSampleResidueWord_lt (h D : ℕ) (hh : 0 < h) (hD : finrank ℚ_[p] L ≤ D)
    (a : Fin m → integralClosure ℤ_[p] L) : vacuumSampleResidueWord L h a < (p^h)^(m*D) := by
  have hBase : 1 < p^h := Nat.one_lt_pow hh.ne' (Fact.out : p.Prime).one_lt
  refine (Nat.ofDigits_lt_base_pow_length hBase (vacuumSampleResidueDigits_lt L h a)).trans_le ?_
  apply Nat.pow_le_pow_right hBase.le
  simpa only [vacuumSampleResidueDigits, List.length_ofFn] using Nat.mul_le_mul_left m hD

/-- The natural word reads the exact basis-coordinate residue of the
marked finite vacuum sample. -/
theorem vacuumSampleResidueWord_digit (h : ℕ) (a : Fin m → integralClosure ℤ_[p] L)
    (i : Fin m) (j : Fin (finrank ℚ_[p] L)) :
    (vacuumSampleResidueWord L h a / (p^h)^(j.val + finrank ℚ_[p] L * i.val)) % p^h =
      (padicResidueCoordinates L h (a i) j).val := by
  let t : Fin (m * finrank ℚ_[p] L) := finProdFinEquiv (i, j)
  have ht : t.val < (vacuumSampleResidueDigits L h a).length := by
    simpa only [vacuumSampleResidueDigits, List.length_ofFn] using t.isLt
  change (Nat.ofDigits (p^h) (vacuumSampleResidueDigits L h a) / (p^h)^t.val) % p^h = _
  rw [Nat.ofDigits_div_pow_eq_ofDigits_drop _ (pow_pos (Fact.out : p.Prime).pos _) _
      (vacuumSampleResidueDigits_lt L h a), List.drop_eq_getElem_cons ht, Nat.ofDigits_cons,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (vacuumSampleResidueDigits_lt L h a _ (List.getElem_mem ht))]
  simp only [vacuumSampleResidueDigits, List.getElem_ofFn]
  rw [show (⟨t.val, t.isLt⟩ : Fin _) = t from Fin.ext rfl]
  simp only [t, Equiv.symm_apply_apply]

namespace Parameters

open NumberField Space stdLattice

variable {P : Parameters} {s : ℕ} {Γ : Type} [Fintype Γ] {c : ℂ} [PadicPlace p]

/-- The actual finite vacuum values and the corresponding residue
multiplication table have bounded codes at the same precision and in
the same local integral basis. -/
theorem RankOneVacuumFourierWitness.exists_residueCode_for_rankVacuumSamples
    (W : P.RankOneVacuumFourierWitness s Γ c) {n : Type} [Fintype n] [DecidableEq n]
    {ε : n → ℤˣ} (V : Space (P.E s) n ε) [V.IsStd]
    (x : Fin m → n → 𝔸f (P.E s)) (M : ℕ) (hM : 0 < M)
    (hx : ∀ j i, (M : 𝔸f (P.E s)) * x j i ∈ Ô (P.E s)) (h : ℕ) (hh : 0 < h) :
    let D := 2 * (((12 * Fintype.card (ClassGroup (𝓞 P.K))) *
      (2 * ((M * P.q₁ s) * P.q₁ s ^ 3)^2)^2) * (2 * ((M * P.q₁ s) * P.q₁ s)^2))
    ∃ (L : IntermediateField ℚ_[p] (PadicAlgCl p)) (_ : Module.Finite ℚ_[p] L),
      finrank ℚ_[p] L ≤ D ∧
      ∃ (a : Fin m → integralClosure ℤ_[p] L) (values products : ℕ),
        values < (p^h)^(m*D) ∧ products < (p^h)^(D^3) ∧
        products = padicResidueTableWord L h ∧
        (∀ j, (((a j : L) : PadicAlgCl p) : ℂ_[p]) =
          ιₚ ((c ^ Fintype.card n • V.vacElem) (finVec (x j)))) ∧
        ∀ i (j : Fin (finrank ℚ_[p] L)),
          (values / (p^h)^(j.val + finrank ℚ_[p] L * i.val)) % p^h =
            (padicResidueCoordinates L h (a i) j).val := by
  obtain ⟨L, hFinite, hDim, a, ha⟩ := W.exists_integral_field_for_rankVacuumSamples V x M hM hx
  exact ⟨L, hFinite, hDim, a, vacuumSampleResidueWord L h a, padicResidueTableWord L h,
    vacuumSampleResidueWord_lt L h _ hh hDim a, padicResidueTableWord_lt L h _ hh hDim,
    rfl, ha, vacuumSampleResidueWord_digit L h a⟩

end Parameters

end New

end
