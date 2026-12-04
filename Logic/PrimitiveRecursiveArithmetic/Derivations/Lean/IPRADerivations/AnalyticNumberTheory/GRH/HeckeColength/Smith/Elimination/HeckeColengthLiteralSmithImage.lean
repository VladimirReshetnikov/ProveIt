import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthLiteralSmithCarrier
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs

/-! Lift the actual numerical carrier from the original quotient into the selected image. -/

noncomputable section

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthLiteralSmithImage

open Matrix Finset Polynomial
open HeckeColengthLiteralSmithCarrier (smithPrimeMonicWord literalSmithCarrier literal_smith_carrier_certificate)
open scoped BigOperators Polynomial

set_option autoImplicit false
set_option maxHeartbeats 570000

variable {O : Type*} [CommRing O] [IsLocalRing O]

private theorem det_dvd_from_quotient {a x : O} (ha : ¬IsUnit a) (e : ℕ) :
    let q := Ideal.Quotient.mk (Ideal.span ({a^(e+1)} : Set O))
    q x ∣ q (a^e) → x ∣ a^e := by
  intro q h
  obtain ⟨y, hy⟩ := h
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  have same : q (a^e) = q (x*b) := by simpa only [map_mul] using hy
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 same)
  have maxMem : a ∈ IsLocalRing.maximalIdeal O := ha
  obtain ⟨u, hu⟩ := IsLocalRing.isUnit_one_sub_self_of_mem_nonunits (a*c)
    ((IsLocalRing.maximalIdeal O).mul_mem_right c maxMem)
  have rel : x*b = a^e * (1 - a*c) := by
    calc
      _ = a^e - (a^e - x*b) := by rw [sub_sub_cancel]
      _ = a^e - a^(e+1)*c := by rw [hc]
      _ = _ := by rw [pow_succ]; ring
  refine ⟨b * (↑u⁻¹ : O), ?_⟩
  calc
    _ = (a^e * (1 - a*c)) * (↑u⁻¹ : O) := by rw [← hu]; simp [_root_.mul_assoc]
    _ = _ := by rw [← rel, _root_.mul_assoc]

omit [IsLocalRing O] in
private theorem power_dvd_from_quotient {a x : O} {j h : ℕ} (hj : j ≤ h) :
    let q := Ideal.Quotient.mk (Ideal.span ({a^h} : Set O))
    q (a^j) ∣ q x → a^j ∣ x := by
  intro q hx
  obtain ⟨u, hu⟩ := hx
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective u
  have same : q x = q (a^j*y) := by simpa only [map_mul] using hu
  have diff : a^h ∣ x - a^j*y := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 same)
  simpa only [sub_add_cancel] using _root_.dvd_add ((pow_dvd_pow a hj).trans diff) (_root_.dvd_mul_right (a^j) y)

/-- Lift the literal finite carrier to a square native matrix. The
transpose sends the original coordinate space into the original
selected image and has determinant dividing the source cost. -/
theorem literal_smith_carrier_selected_image
    (p d S W X m H : ℕ) (hp : p.Prime) (hd : 0 < d) (hm : 0 < m)
    (budget : (∑ j : Fin m, (X / (H+2)^j.val) % (H+2)) ≤ H)
    (nonunit : ¬IsUnit (p : O))
    (A : Matrix (Fin m) (Fin m) O) (g : (Matrix (Fin m) (Fin m) O)ˣ) (E : Fin m → ℕ)
    (projection : ∀ x : Fin m → O, x ∈ A.mulVecLin.range ↔
      ∀ j, (p : O)^(E j) ∣ (g⁻¹.val *ᵥ x) j)
    (exponents : ∀ j, (X / (H+2)^j.val) % (H+2) = E j) :
    let I := Ideal.span ({(p : O)^(H+1)} : Set O)
    let Q := Ideal.Quotient.mk I
    ∀ (φ : ZMod (p^(H+1)) →+* O ⧸ I) (z : O ⧸ I),
      (Polynomial.X^d + ∑ i ∈ Finset.range d,
        monomial i (((smithPrimeMonicWord p d / p^i) % p : ℕ) : ZMod (p^(H+1)))).eval₂ φ z = 0 →
      (∀ i j : Fin m, (∑ l : Fin d,
        φ (((W / (p^(H+1))^(l.val+d*(j.val+m*i.val))) % p^(H+1) : ℕ) : ZMod (p^(H+1))) * z^l.val) =
        Q (g⁻¹.val j i)) →
      ∃ K : Matrix (Fin m) (Fin m) O,
        K.map Q = literalSmithCarrier p d S W X m H φ z ∧ K.det ∣ (p : O)^H ∧
          K.transpose.mulVecLin.range ≤ A.mulVecLin.range := by
  intro I Q φ z root rows
  let U := literalSmithCarrier p d S W X m H φ z
  let P : Matrix (Fin m) (Fin m) O := fun i j => g⁻¹.val j i
  have cert := literal_smith_carrier_certificate p d S W X m H hp hd hm budget φ z root
  let Y : Matrix (Fin m) (Fin m) (O ⧸ I) := fun i j =>
    ∑ l : Fin d, φ (((W / (p^(H+1))^(l.val+d*(j.val+m*i.val))) % p^(H+1) : ℕ) :
      ZMod (p^(H+1))) * z^l.val
  have read : Y = P.map Q := funext fun i => funext fun j => rows i j
  change U.det ∣ (p : O ⧸ I)^H ∧
    (∀ i j, (p : O ⧸ I)^((X / (H+2)^j.val) % (H+2)) ∣ (U * Y) i j) at cert
  rw [read] at cert
  have detBound : U.det ∣ Q ((p : O)^H) := by simpa only [map_pow, map_natCast] using cert.1
  have carries : ∀ i j, Q ((p : O)^(E j)) ∣ (U * P.map Q) i j := by
    intro i j
    simpa only [map_pow, map_natCast, exponents] using cert.2 i j
  choose lift liftRead using fun i j => Ideal.Quotient.mk_surjective (U i j)
  let K : Matrix (Fin m) (Fin m) O := lift
  have lifted : K.map Q = U := by
    ext i j
    exact liftRead i j
  have hDetRead : Q K.det = U.det := by
    rw [RingHom.map_det, show Q.mapMatrix K = K.map Q from rfl, lifted]
  have hDet : K.det ∣ (p : O)^H := det_dvd_from_quotient nonunit H (hDetRead.symm ▸ detBound)
  refine ⟨K, lifted, hDet, ?_⟩
  rw [Matrix.range_mulVecLin]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨i, rfl⟩
  apply (projection _).2
  intro j
  have Etotal : (∑ j, E j) ≤ H := by simpa only [exponents] using budget
  have Ej : E j ≤ H+1 :=
    (single_le_sum (f := E) (fun k _ => Nat.zero_le (E k)) (mem_univ j)).trans (Etotal.trans (Nat.le_succ H))
  have mapped : Q ((K*P) i j) = (U * P.map Q) i j := by
    have h : (K*P).map Q = U * P.map Q := by rw [Matrix.map_mul, lifted]
    exact congrArg (fun M : Matrix (Fin m) (Fin m) (O ⧸ I) => M i j) h
  have projected : (g⁻¹.val *ᵥ K.transpose.col i) j = (K*P) i j := by
    simp only [mulVec, dotProduct, Matrix.mul_apply, Matrix.col, transpose_apply, P]
    exact Finset.sum_congr rfl fun _ _ => _root_.mul_comm _ _
  rw [projected]
  apply power_dvd_from_quotient Ej
  rw [mapped]
  exact carries i j

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthLiteralSmithImage

end
