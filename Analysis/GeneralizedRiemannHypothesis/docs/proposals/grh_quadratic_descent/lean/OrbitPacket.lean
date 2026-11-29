import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Coprime.Lemmas

/-! A single monic annihilator for a finite family and all its conjugates.
The polynomial controlling the unit may be any fixed polynomial. -/

open Polynomial Finset

namespace OrbitPacket

variable {R J : Type*} [CommRing R] [Fintype J]

noncomputable def packet (τ : R →+* R) (p : ℕ) (q : J → R[X]) : R[X] :=
  ∏ j, ∏ i ∈ range p, (q j).map (τ ^ i)

theorem packet_monic (τ : R →+* R) (p : ℕ) (q : J → R[X])
    (hq : ∀ j, (q j).Monic) : (packet τ p q).Monic :=
  monic_prod_of_monic _ _ fun j _ ↦ monic_prod_of_monic _ _ fun i _ ↦ (hq j).map (τ ^ i)

theorem packet_fixed (τ : R →+* R) {p : ℕ} (ht : τ ^ p = 1) (q : J → R[X]) :
    (packet τ p q).map τ = packet τ p q := by
  unfold packet
  rw [Polynomial.map_prod]
  refine prod_congr rfl fun j _ ↦ ?_
  rw [Polynomial.map_prod]
  cases p with
  | zero => simp
  | succ k =>
    have hstep (i : ℕ) : ((q j).map (τ ^ i)).map τ = (q j).map (τ ^ (i + 1)) := by
      rw [Polynomial.map_map, pow_succ', RingHom.mul_def]
    simp_rw [hstep]
    rw [prod_range_succ, prod_range_succ' (fun i ↦ (q j).map (τ ^ i)) k, ht, pow_zero]

theorem conjugate_dvd_packet (τ : R →+* R) {p : ℕ} (q : J → R[X]) (j : J)
    {i : ℕ} (hi : i < p) : (q j).map (τ ^ i) ∣ packet τ p q :=
by
    let orbit (a : J) : R[X] := ∏ k ∈ range p, (q a).map (τ ^ k)
    have hj : (q j).map (τ ^ i) ∣ orbit j :=
      dvd_prod_of_mem (fun k : ℕ ↦ (q j).map (τ ^ k)) (mem_range.mpr hi)
    exact hj.trans (dvd_prod_of_mem orbit (mem_univ j))

theorem dvd_packet (τ : R →+* R) {p : ℕ} (hp : 0 < p) (q : J → R[X]) (j : J) :
    q j ∣ packet τ p q := by
  simpa [RingHom.one_def] using conjugate_dvd_packet τ q j hp

theorem packet_coprime (τ : R →+* R) (p : ℕ) (q : J → R[X]) {u : R[X]}
    (hu : u.map τ = u) (hq : ∀ j, IsCoprime (q j) u) : IsCoprime (packet τ p q) u := by
  have hi (i : ℕ) : u.map (τ ^ i) = u := by
    induction i with
    | zero => simp [RingHom.one_def]
    | succ i ih => rw [pow_succ', RingHom.mul_def, ← Polynomial.map_map, ih, hu]
  refine IsCoprime.prod_left fun j _ ↦ IsCoprime.prod_left fun i _ ↦ ?_
  simpa only [Polynomial.coe_mapRingHom, hi] using (hq j).map (Polynomial.mapRingHom (τ ^ i))

theorem exists_fixed_packet (τ : R →+* R) {p : ℕ} (hp : 0 < p) (ht : τ ^ p = 1)
    {m : R} (hm : τ m = m) (q : J → R[X]) (hq : ∀ j, (q j).Monic)
    (hc : ∀ j, IsCoprime (q j) (1 + C m * X)) :
    ∃ P : R[X], P.Monic ∧ P.map τ = P ∧ IsCoprime P (1 + C m * X) ∧
      (∀ j, q j ∣ P) ∧ ∀ j i, i < p → (q j).map (τ ^ i) ∣ P :=
  ⟨packet τ p q, packet_monic _ _ _ hq, packet_fixed _ ht _,
    packet_coprime _ _ _ (by simp [hm]) hc, dvd_packet _ hp _, fun j _ ↦ conjugate_dvd_packet _ _ j⟩

#print axioms exists_fixed_packet

end OrbitPacket

namespace OrbitPacket

open Polynomial
variable {R : Type*} [CommRing R]

/-- The Hermitian branch can use the self-conjugate multiple q*bar(q).
The same linear unit is invertible modulo that polynomial. -/
theorem hermitian_modulus (e : R →+* R) (he : Function.Involutive e)
    {m : R} (hm : e m = m) (q : R[X]) (hq : q.Monic)
    (hc : IsCoprime q (1 + C m * X)) :
    (q * q.map e).Monic ∧ (q * q.map e).map e = q * q.map e ∧
      IsCoprime (q * q.map e) (1 + C m * X) ∧ q ∣ q * q.map e := by
  have he_id : e.comp e = RingHom.id R := RingHom.ext he
  have hcopy : IsCoprime (q.map e) (1 + C m * X) := by
    simpa [Polynomial.coe_mapRingHom, hm] using hc.map (Polynomial.mapRingHom e)
  exact ⟨hq.mul (hq.map e), by simp [Polynomial.map_mul, Polynomial.map_map, he_id, mul_comm],
    hc.mul_left hcopy, dvd_mul_right ..⟩

#print axioms hermitian_modulus

end OrbitPacket
