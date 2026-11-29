import RootNormTransport
import Mathlib.RingTheory.Polynomial.Subring

/-! Descent of a unit to the characteristic-polynomial quotient over fixed scalars. -/
namespace RootNormTransport
open AdjoinRoot Polynomial

variable {O : Type*} [CommRing O] {Q : O[X]} {τ : O →+* O}

theorem normalForm_map (hQ : Q.map τ = Q) (hm : Q.Monic) (v : AdjoinRoot Q) :
    (modByMonicHom hm v).map τ = modByMonicHom hm (coeffAction τ hQ v) := by
  obtain ⟨x,rfl⟩ := mk_surjective v
  simp [coeffAction_mk, map_modByMonic τ hm, hQ]

theorem fixed_polynomial_lift (v : O[X]) (hv : v.map τ = v) :
    ∃ w : (τ.eqLocus 1)[X], w.map (τ.eqLocus 1).subtype = v := by
  classical
  apply Exists.intro (v.toSubring (τ.eqLocus 1) ?_)
  · exact v.map_toSubring _ _
  · intro a ha
    obtain ⟨n, -, rfl⟩ := Finset.mem_image.mp ha
    change τ (v.coeff n) = v.coeff n
    simpa using congrArg (fun f : O[X] ↦ f.coeff n) hv

/-- Suppose Q and h have coefficients fixed by τ. If h is invertible mod Q over O,
it already has an inverse in the quotient over the fixed subring. The preselected
descents q and f are arbitrary. -/
theorem inverse_over_fixed_ring (hQ : Q.map τ = Q) (hm : Q.Monic)
    (h : O[X]) (hh : h.map τ = h) (hunit : IsUnit (mk Q h))
    (q f : (τ.eqLocus 1)[X]) (hq : q.map (τ.eqLocus 1).subtype = Q)
    (hf : f.map (τ.eqLocus 1).subtype = h) (hqMonic : q.Monic) :
    ∃ w : (τ.eqLocus 1)[X], mk q f * mk q w = 1 := by
  let u := hunit.unit
  have hu : (u : AdjoinRoot Q) = mk Q h := hunit.unit_spec
  have hfix : coeffAction τ hQ (u : AdjoinRoot Q) = u := by simp [hu, coeffAction_mk, hh]
  have hfixInv : coeffAction τ hQ (↑u⁻¹ : AdjoinRoot Q) = (↑u⁻¹ : AdjoinRoot Q) := by
    have heq : u.map (coeffAction τ hQ).toMonoidHom = u := Units.ext hfix
    exact congrArg Units.val (congrArg Inv.inv heq)
  let v := modByMonicHom hm (↑u⁻¹ : AdjoinRoot Q)
  have hv : v.map τ = v := by simp [v, normalForm_map hQ hm, hfixInv]
  obtain ⟨w, hw⟩ := fixed_polynomial_lift v hv
  refine ⟨w, ?_⟩
  have hd : Q ∣ h * v - 1 := by
    apply (AdjoinRoot.mk_eq_mk (f := Q)).mp
    rw [map_mul, mk_leftInverse hm, ← hu, map_one, Units.mul_inv]
  have hd' : q ∣ f * w - 1 := by
    apply (Polynomial.map_dvd_map _ (τ.eqLocus 1).subtype_injective hqMonic).mp
    simpa [Polynomial.map_sub, Polynomial.map_mul, hq, hf, hw] using hd
  rw [← map_mul, ← map_one (mk q)]
  exact (AdjoinRoot.mk_eq_mk (f := q)).mpr hd'

#print axioms inverse_over_fixed_ring
end RootNormTransport
