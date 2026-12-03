import Lib.CM.FiniteCurveJetOrbit

/-!
# Bounded conjugates of the actual torsion-translated theta series

For a finite family of CM rational shifts with common denominator N,
the source conjugation theorem uses a single period for all the shifts.
Reducing the two lattice coordinates of that period modulo 2*N^2
preserves each of the corresponding translated sections.
-/

noncomputable section

namespace New.CMLattice

open PeriodPair ComplexConjugate

variable {d : ℕ} [PrimeSevenModEight d] (C : CMLattice d)

def periodResidueRepresentative {q : ℕ} (a b : Fin q) : ℂ :=
  (a.val : ℂ) * C.ω₁ + (b.val : ℂ) * C.ω₂

omit [PrimeSevenModEight d] in
private theorem periodResidueRepresentative_mem {q : ℕ} (a b : Fin q) :
    C.periodResidueRepresentative a b ∈ C.Λ := by
  simpa [periodResidueRepresentative] using add_mem
    (nsmul_mem C.ω₁_mem_lattice a.val) (nsmul_mem C.ω₂_mem_lattice b.val)

private theorem exists_fin_for_modulus (q : ℕ) (hq : 0 < q) (a : ℤ) :
    ∃ r : Fin q, a = (r.val : ℤ) + (q : ℤ) * (a / q) := by
  have qpos : 0 < (q : ℤ) := by exact_mod_cast hq
  have hn : 0 ≤ a % (q : ℤ) := Int.emod_nonneg _ qpos.ne'
  have hlt := Int.emod_lt_of_pos a qpos
  let r : Fin q := ⟨(a % (q : ℤ)).toNat, by omega⟩
  refine ⟨r, ?_⟩
  rw [show (r.val : ℤ) = a % (q : ℤ) from Int.toNat_of_nonneg hn]
  exact (Int.emod_add_mul_ediv a (q : ℤ)).symm

omit [PrimeSevenModEight d] in
/-- Two residue digits of width q specify a representative of any
period modulo q times the period lattice. -/
private theorem exists_period_residue (q : ℕ) (hq : 0 < q) {v : ℂ} (hv : v ∈ C.Λ) :
    ∃ a b : Fin q, ∃ l ∈ C.Λ, v = C.periodResidueRepresentative a b + (q : ℂ) * l := by
  obtain ⟨m, n, rfl⟩ := mem_lattice.mp hv
  obtain ⟨a, ha⟩ := exists_fin_for_modulus q hq m
  obtain ⟨b, hb⟩ := exists_fin_for_modulus q hq n
  refine ⟨a, b, ((m / q : ℤ) : ℂ) * C.ω₁ + ((n / q : ℤ) : ℂ) * C.ω₂,
    mem_lattice.mpr ⟨m/q, n/q, rfl⟩, ?_⟩
  have ha' : (m : ℂ) = (a.val : ℂ) + (q : ℂ) * ((m / q : ℤ) : ℂ) := by exact_mod_cast ha
  have hb' : (n : ℂ) = (b.val : ℂ) + (q : ℂ) * ((n / q : ℤ) : ℂ) := by exact_mod_cast hb
  rw [periodResidueRepresentative]
  linear_combination C.ω₁ * ha' + C.ω₂ * hb'

/-- Every conjugate over the curve field of the entire original family
comes from the same pair of period residues. The bound is independent of
the number of Taylor coefficients retained. -/
theorem torsionTheta_galois_period_residue (Ω : ℂ)
    (hΛ : ∀ {z : ℂ}, z ∈ C.latticeModule ↔ ∃ a ∈ quadInt d, Ω * a = z)
    (S : Finset (QuadField d)) (N : ℕ) (hN : 0 < N)
    (hS : ∀ s ∈ S, (N : ℂ) * (s : ℂ) ∈ quadInt d)
    (σ : Gal(ℂ/QuadField d)) (hσ : σ C.a₁ = C.a₁) :
    ∃ a b : Fin (2*N^2), ∀ s ∈ S,
      taylorVia σ (C.twistedTranslate 1 (s * Ω) C.θ) =
        taylorAtZero (C.twistedTranslate 1 (s * C.periodResidueRepresentative a b) C.θ) := by
  obtain ⟨v, hv, read⟩ := C.exists_taylorVia_twistedTranslate_theta C σ hσ.symm Ω hΛ S
  obtain ⟨a, b, l, hl, hvl⟩ := C.exists_period_residue (2*N^2) (by positivity) hv
  refine ⟨a, b, fun s hs => ?_⟩
  have normalizedPeriod : (N : ℂ) * ((s : ℂ) * C.periodResidueRepresentative a b) ∈ C.Λ := by
    rw [← mul_assoc]
    exact C.mul_mem_of_quadInt (hS s hs) (C.periodResidueRepresentative_mem a b)
  have addedPeriod : ((N : ℂ) * (s : ℂ)) * l ∈ C.Λ :=
    C.mul_mem_of_quadInt (hS s hs) hl
  have shift : (s : ℂ) * v = (s : ℂ) * C.periodResidueRepresentative a b +
      2 * (N : ℂ) * (((N : ℂ) * (s : ℂ)) * l) := by
    rw [hvl, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring
  rw [read s hs, shift, C.twistedTranslate_theta_add_two_mul normalizedPeriod addedPeriod]

end New.CMLattice

end
