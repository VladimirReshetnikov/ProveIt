import QuadraticChart

/-! A monic cover over a coefficient ring with involution.  The specialization
maps onto the original one-generator quotient. The quotient itself does not
need to carry a compatible involution. -/

open Polynomial AdjoinRoot

namespace QuadraticChart

variable {D : Type*} [CommRing D]

theorem exists_invariant_annihilator {A : Type*} [CommRing A] [Algebra D A]
    (e : D →+* D) (he : Function.Involutive e) (s : A) (hs : IsIntegral D s) :
    ∃ P : D[X], P.Monic ∧ P.map e = P ∧ aeval s P = 0 := by
  obtain ⟨p, hp, hps⟩ := hs
  have h_id : e.comp e = RingHom.id D := RingHom.ext he
  refine ⟨p * p.map e, hp.mul (hp.map e), ?_, ?_⟩
  · simp [Polynomial.map_mul, Polynomial.map_map, h_id, mul_comm]
  · change aeval s p = 0 at hps
    simp [hps]

/-- Over the fixed scalars, an invertible linear element in a monogenic
quotient admits a quadratic cover with an invariant coefficient relation. -/
theorem exists_quadratic_specialization (e : D →+* D) (he : Function.Involutive e)
    (f : D[X]) (hf : f.Monic) (m : D) (u : (AdjoinRoot f)ˣ)
    (hu : ↑u = 1 + of f m * root f) :
    ∃ (P : D[X]) (_ : P.Monic) (_ : P.map e = P),
      ∃ π : AdjoinRoot (q (of P m) (root P)) →+* AdjoinRoot f,
        (∀ a : D, π (of _ (of P a)) = of f a) ∧
        π (root _) = root f ∧
        π (of _ (root P)) = root f ^ 2 * ↑u⁻¹ ∧ Function.Surjective π := by
  let s : AdjoinRoot f := root f ^ 2 * ↑u⁻¹
  have h_int := (AdjoinRoot.isIntegral_of_monic hf).isIntegral s
  obtain ⟨P, hP, hPe, hPs⟩ := exists_invariant_annihilator e he s h_int
  let i : AdjoinRoot P →+* AdjoinRoot f := lift (of f) s hPs
  have hi (a : D) : i (of P a) = of f a := lift_of hPs
  have his : i (root P) = s := lift_root hPs
  have hw : (1 + of f m * root f) * ↑u⁻¹ = 1 := hu ▸ u.mul_inv
  have hrel : (q (of P m) (root P)).eval₂ i (root f) = 0 := by
    rw [eval_q, hi, his]
    exact (specialize (of f m) (root f) (↑u⁻¹) hw).1
  let π := lift i (root f) hrel
  have hπ (a : D) : π (of _ (of P a)) = of f a := (lift_of hrel).trans (hi a)
  have hπx : π (root _) = root f := lift_root hrel
  refine ⟨P, hP, hPe, π, hπ, hπx, (lift_of hrel).trans his, ?_⟩
  intro z
  obtain ⟨p, rfl⟩ := (mk_surjective (g := f)) z
  induction p using Polynomial.induction_on' with
  | add a b ha hb =>
    obtain ⟨a', ha'⟩ := ha
    obtain ⟨b', hb'⟩ := hb
    exact ⟨a'+b', by rw [map_add, map_add, ha', hb']⟩
  | monomial n a =>
    exact ⟨of _ (of P a) * (root _) ^ n, by
      rw [map_mul, map_pow, hπ, hπx, ← C_mul_X_pow_eq_monomial, map_mul, map_pow, mk_C, mk_X]⟩

#print axioms exists_invariant_annihilator
#print axioms exists_quadratic_specialization

end QuadraticChart
