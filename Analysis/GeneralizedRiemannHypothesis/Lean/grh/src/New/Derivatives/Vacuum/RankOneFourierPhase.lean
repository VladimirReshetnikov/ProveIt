import Lib.Weil.Construction.FourierInversion

/-!
# The bounded phase of the rank-one Fourier average

The phase at a finite adelic sample is the value of the original
self-dual additive character at a quadratic expression in the three
arguments. Clearing a common denominator bounds its order exactly.
-/

noncomputable section

namespace New.Space

open stdLattice

variable {E : Type} [Field E] [CMType E] [WeilData E]

/-- The argument of the additive character for one summand of the
source rank-one Fourier average. -/
def rankOneFourierPhaseArgument (a b x : 𝔸f E) : 𝔸f E :=
  traceOneAdele * half * star a * a + (half * star b * a + half * star (a + b) * x)

/-- A term of the original finite Fourier average evaluates at the
translated sample and has exactly its displayed additive phase. -/
theorem rankOne_finHeisenberg_translate_value {ε : Unit → ℤˣ} (V : Space E Unit ε)
    (a b x : 𝔸f E) (F : 𝒮 V) :
    V.finHeisenbergOp (fun _ => a) (V.ϱ (finVec (fun _ => b)) F) (finVec (fun _ => x)) =
      selfDualAddChar E (rankOneFourierPhaseArgument a b x) * (F (finVec (fun _ => x + (a + b)))) := by
  rw [← theta_rho]
  simp only [rankOneFourierPhaseArgument, finHeisenbergOp, semichar, _root_.smul_apply, map_smul,
    rho_finVec_rho_finVec, smul_eq_mul, ← mul_assoc, ← AddChar.map_add_eq_mul, theta_rho,
    dotProduct, Fintype.sum_unique, Pi.star_apply, Pi.add_apply]
  rfl

/-- If one denominator clears the three finite adelic arguments, the
actual phase has order dividing twice the square of that denominator. -/
theorem rankOneFourierPhase_pow_eq_one (M : ℕ) (a b x : 𝔸f E)
    (ha : (M : 𝔸f E) * a ∈ Ô E) (hb : (M : 𝔸f E) * b ∈ Ô E)
    (hx : (M : 𝔸f E) * x ∈ Ô E) :
    selfDualAddChar E (rankOneFourierPhaseArgument a b x) ^ (2 * M^2) = 1 := by
  let Q : 𝔸f E := traceOneAdele * star a * a + (star b * a + star (a + b) * x)
  have hPhase : rankOneFourierPhaseArgument a b x = half * Q := by
    unfold rankOneFourierPhaseArgument Q
    ring
  have hHalf : ((2 * M^2 : ℕ) : 𝔸f E) * half = (M : 𝔸f E)^2 := by
    push_cast
    rw [mul_right_comm, two_mul_half, one_mul]
  have hArg : (2 * M^2) • rankOneFourierPhaseArgument a b x =
      traceOneAdele * star ((M : 𝔸f E) * a) * ((M : 𝔸f E) * a) +
        (star ((M : 𝔸f E) * b) * ((M : 𝔸f E) * a) +
          star ((M : 𝔸f E) * a + (M : 𝔸f E) * b) * ((M : 𝔸f E) * x)) := by
    rw [nsmul_eq_mul, hPhase, ← mul_assoc, hHalf]
    simp only [Q, star_mul, star_add, star_natCast]
    ring
  rw [← AddChar.map_nsmul_eq_pow, hArg]
  exact selfDualAddChar_eq_one_of_mem
    (add_mem (mul_mem (mul_mem traceOneAdele_mem (star_mem_Ô ha)) ha)
      (add_mem (mul_mem (star_mem_Ô hb) ha) (mul_mem (star_mem_Ô (add_mem ha hb)) hx)))

end New.Space

end
