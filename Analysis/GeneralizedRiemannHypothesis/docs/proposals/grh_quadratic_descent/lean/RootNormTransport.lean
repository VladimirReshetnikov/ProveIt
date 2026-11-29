import Mathlib.RingTheory.AdjoinRoot

/-!
# Relative norm transport at a characteristic-polynomial quotient

The norm-surjectivity input is supplied by
`New.IsTameAtLevel.exists_prod_range_pow_apply_eq` in the GRH project.
The polynomial product in the conclusion is exactly the expansion in
`New.twistedNorm_map_eq_prod`. The target algebra may be noncommutative.
-/
namespace RootNormTransport

open Polynomial AdjoinRoot Finset

variable {O : Type*} [CommRing O] {Q : O[X]} (τ : O →+* O)

noncomputable def coeffAction (hQ : Q.map τ = Q) : AdjoinRoot Q →+* AdjoinRoot Q :=
  AdjoinRoot.map τ Q Q (by rw [hQ])

theorem coeffAction_mk (hQ : Q.map τ = Q) (v : O[X]) :
    coeffAction τ hQ (mk Q v) = mk Q (v.map τ) := by
  induction v using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n a => simp [← C_mul_X_pow_eq_monomial, coeffAction, mk_X]

theorem coeffAction_pow_mk (hQ : Q.map τ = Q) (i : ℕ) (v : O[X]) :
    (coeffAction τ hQ ^ i) (mk Q v) = mk Q (v.map (τ ^ i)) := by
  induction i generalizing v with
  | zero => simp [RingHom.one_def]
  | succ i ih => simp only [pow_succ, RingHom.mul_def, RingHom.comp_apply, coeffAction_mk, ih,
      Polynomial.map_map]

theorem coeffAction_pow_eq_one (hQ : Q.map τ = Q) (p : ℕ) (hτ : τ ^ p = 1) :
    coeffAction τ hQ ^ p = 1 := by
  ext w
  · simpa [← mk_C, hτ, RingHom.one_def] using coeffAction_pow_mk τ hQ p (C w)
  · simpa [← mk_X, hτ, RingHom.one_def] using coeffAction_pow_mk τ hQ p X

/-- Root specialization only needs divisibility in the commutative polynomial ring. -/
theorem eval_of_mk_eq {U V : O[X]} (h : mk Q U = mk Q V)
    {A : Type*} [Ring A] [Algebra O A] {b : A} (hb : aeval b Q = 0) :
    aeval b U = aeval b V := by
  obtain ⟨w, hw⟩ := AdjoinRoot.mk_eq_mk.mp h
  have he := congrArg (aeval b) hw
  simpa [hb, sub_eq_zero] using he

universe w in
theorem norm_lift_all_roots (hQ : Q.map τ = Q) (m : O) (p k : ℕ) (y : O[X])
    (hunit : IsUnit (mk Q (1 + m • (X ^ (1-k) * y))))
    (hfix : coeffAction τ hQ (mk Q (1 + m • (X ^ (1-k) * y))) = mk Q (1 + m • (X ^ (1-k) * y)))
    (Tame : Prop)
    (hsurj : Tame → ∀ g : AdjoinRoot Q, IsUnit g → coeffAction τ hQ g = g →
      of Q m ∣ g - 1 → ∃ u : (AdjoinRoot Q)ˣ,
        of Q m ∣ (u : AdjoinRoot Q) - 1 ∧ of Q m ∣ (↑u⁻¹ : AdjoinRoot Q) - 1 ∧
        ∏ i ∈ range p, (coeffAction τ hQ ^ i) u = g) :
    ∃ z z' : O[X], ∀ {A : Type w} [Ring A] [Algebra O A] {b : A},
      aeval b Q = 0 → Tame →
      aeval b ((1 + m • z') * (1 + m • z)) = 1 ∧
      aeval b (∏ i ∈ range p, (1 + m • z).map (τ ^ i)) =
          aeval b (1 + m • (X ^ (1-k) * y)) := by
  classical
  by_cases ht : Tame
  · let g := mk Q (1 + m • (X ^ (1-k) * y))
    have hlev : of Q m ∣ g - 1 := by
      exact ⟨mk Q (X ^ (1-k) * y), by simp [g, smul_eq_C_mul]⟩
    obtain ⟨u, ⟨v,hv⟩, ⟨w,hw⟩, hn⟩ := hsurj ht g hunit hfix hlev
    obtain ⟨z,rfl⟩ := mk_surjective v
    obtain ⟨z',rfl⟩ := mk_surjective w
    have hu : mk Q (1 + m • z) = u := by
      simpa [smul_eq_C_mul, sub_eq_iff_eq_add', eq_comm] using hv
    have hu' : mk Q (1 + m • z') = (↑u⁻¹ : AdjoinRoot Q) := by
      simpa [smul_eq_C_mul, sub_eq_iff_eq_add', eq_comm] using hw
    have hi : mk Q ((1 + m • z') * (1 + m • z)) = mk Q 1 := by simp [hu, hu']
    have hn' : mk Q (∏ i ∈ range p, (1 + m • z).map (τ ^ i)) = g := by
      rw [map_prod]
      simpa only [← coeffAction_pow_mk τ hQ, hu] using hn
    refine ⟨z, z', fun hb _ ↦ ⟨?_, eval_of_mk_eq hn' hb⟩⟩
    simpa using eval_of_mk_eq hi hb
  · exact ⟨0, 0, fun _ ht' => (ht ht').elim⟩

#print axioms coeffAction_pow_eq_one
#print axioms norm_lift_all_roots

end RootNormTransport
