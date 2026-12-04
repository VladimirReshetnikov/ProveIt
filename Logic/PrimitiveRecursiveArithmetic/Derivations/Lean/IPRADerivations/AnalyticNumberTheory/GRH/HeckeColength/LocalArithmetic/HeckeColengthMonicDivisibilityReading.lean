import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicTensorReading
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Residue.PacketDivides

/-!
# Read the packet divisibility test in the prime residue field

Coded multiplication at the packet's length is equivalent to exact
multiplication of the corresponding monic polynomials.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMonicDivisibilityReading

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA
  (termValue naturalTerms naturalTerms_sound)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (append_bound)
open StandardArithmetic (eval_monus eval_pw eval_succ holds_le holds_lt)
open StandardGaussianFiniteFolds (eval_numeral)
open HeckeColengthPackedMinor (read_digit)
open HeckeColengthExponentReading (word_eq_of_digits)
open HeckeColengthMonicArithmeticReading (residueWordPolynomial residue_word_polynomial_coeff_ge
  residue_word_polynomial_coeff_of_bound read_product_word_polynomial_at)
open HeckeColengthMonicTensorReading (residueMonicPolynomial read_full_monic_coefficient)
open Polynomial
open scoped Polynomial

set_option autoImplicit false
set_option maxHeartbeats 550000

variable {k : ℕ}

private theorem residue_word_degree_lt (p d W : ℕ) :
    (residueWordPolynomial p d W).degree < d :=
  (degree_lt_iff_coeff_zero _ _).2 fun i hi ↦
    residue_word_polynomial_coeff_ge p d W i hi

theorem residue_monic_polynomial_monic {p : ℕ} [Fact p.Prime] (d W : ℕ) :
    (residueMonicPolynomial p d W).Monic :=
  monic_X_pow_add (residue_word_degree_lt p d W)

theorem residue_monic_polynomial_natDegree {p : ℕ} [Fact p.Prime] (d W : ℕ) :
    (residueMonicPolynomial p d W).natDegree = d := by
  apply natDegree_eq_of_degree_eq_some
  unfold residueMonicPolynomial
  rw [degree_add_eq_left_of_degree_lt, degree_X_pow]
  rw [degree_X_pow]
  exact residue_word_degree_lt p d W

private theorem full_word_bound (p d W : PTm k) (e : Fin k → ℕ)
    (hp : 1 < termValue p e) (hW : termValue W e < (termValue p e)^termValue d e) :
    termValue (fullWord p d W) e < (termValue p e)^(termValue d e+1) := by
  have validW := (holds_lt W (pw p d) e).2 (by rw [eval_pw]; exact hW)
  have validP := (holds_lt one p e).2 (by rw [show termValue (one : PTm k) e = 1 from eval_numeral 1 e]; exact hp)
  have h := naturalTerms_sound (append_bound (Γ := [lt W (pw p d), lt one p])
    p d W one Prf.hyp0 Prf.hyp0.wk) e (by simp [validW, validP])
  simpa only [eval_pw, eval_succ] using (holds_lt (fullWord p d W) _ e).1 h

private theorem read_coef (p A j : PTm k) (e : Fin k → ℕ) (hp : 0 < termValue p e) :
    termValue (coef p A j) e = (termValue A e / (termValue p e)^termValue j e) % termValue p e :=
  read_digit p A j e hp

private theorem full_word_polynomial (p d W : PTm k) (e : Fin k → ℕ)
    (hp : 1 < termValue p e) (hW : termValue W e < (termValue p e)^termValue d e) :
    residueWordPolynomial (termValue p e) (termValue d e+1) (termValue (fullWord p d W) e) =
      residueMonicPolynomial (termValue p e) (termValue d e) (termValue W e) := by
  ext i
  rw [residue_word_polynomial_coeff_of_bound _ _ _ _ (by omega) (full_word_bound p d W e hp hW)]
  have h := read_full_monic_coefficient p d W e hp (by rw [eval_pw]; exact hW) i
  rw [read_coef _ _ _ _ (by omega), eval_numeral] at h
  exact h

private theorem monic_word_product_at (p a A b B d : PTm k) (e : Fin k → ℕ)
    (hp : 1 < termValue p e)
    (hA : termValue A e < (termValue p e)^termValue a e)
    (hB : termValue B e < (termValue p e)^termValue b e)
    (i : ℕ) (hi : i ≤ termValue d e) :
    (termValue (coef p (pmul p (succ d) (fullWord p a A) (fullWord p b B)) (num i)) e :
      ZMod (termValue p e)) =
      (residueMonicPolynomial (termValue p e) (termValue a e) (termValue A e) *
        residueMonicPolynomial (termValue p e) (termValue b e) (termValue B e)).coeff i := by
  have h := read_product_word_polynomial_at p (succ d) (fullWord p a A) (fullWord p b B) (num i)
    (termValue a e + 1) (termValue b e + 1) e (by omega)
    (by rw [eval_succ, eval_numeral]; exact Nat.lt_succ_of_le hi)
    (full_word_bound p a A e hp hA) (full_word_bound p b B e hp hB)
  simpa only [full_word_polynomial p a A e hp hA, full_word_polynomial p b B e hp hB,
    eval_numeral] using h

/-- The actual packet bit proves a monic factorization in the same
prime residue field. The accompanying word is the packet's quotient. -/
theorem monic_factor_of_divides (p a A d W : PTm k) (e : Fin k → ℕ)
    [Fact (termValue p e).Prime]
    (hA : termValue A e < (termValue p e)^termValue a e)
    (hW : termValue W e < (termValue p e)^termValue d e)
    (hdiv : termValue (app PacketPolynomial.divides (five p a A d W)) e = 1) :
    termValue a e ≤ termValue d e ∧
      ∃ B < (termValue p e)^(termValue d e-termValue a e),
        residueMonicPolynomial (termValue p e) (termValue d e) (termValue W e) =
        residueMonicPolynomial (termValue p e) (termValue a e) (termValue A e) *
        residueMonicPolynomial (termValue p e) (termValue d e-termValue a e) B := by
  have prime : (termValue p e).Prime := Fact.out
  let b := monus d a
  let B := quotWord (five p a A d W)
  let test := app PacketPolynomial.divides (five p a A d W)
  let Δ := [test ≐ one, lt W (pw p d), lt A (pw p a), le (num 2) p]
  have p2 := (holds_le (num 2) p e).2 (by rw [eval_numeral]; exact prime.two_le)
  have av := (holds_lt A (pw p a) e).2 (by rw [eval_pw]; exact hA)
  have wv := (holds_lt W (pw p d) e).2 (by rw [eval_pw]; exact hW)
  have pass : naturalTerms.Holds (test ≐ one) e := hdiv.trans (eval_numeral 1 e).symm
  have all := word_of_divides (Γ := Δ) (p := p) (e := a) (a := A) (d := d) (w := W)
    Prf.hyp0.wk.wk.wk Prf.hyp0.wk.wk Prf.hyp0.wk Prf.hyp0
  have env : ∀ F ∈ Δ, naturalTerms.Holds F e := by simp [Δ, p2, av, wv, pass]
  have had := (holds_le a d e).1 (naturalTerms_sound (.andE₁ all) e env)
  have bw : termValue B e < (termValue p e)^termValue b e := by
    simpa only [eval_pw] using (holds_lt B (pw p b) e).1
      (naturalTerms_sound (.andE₁ (.andE₂ all)) e env)
  have bdeg : termValue b e = termValue d e-termValue a e := eval_monus d a e
  have prod := naturalTerms_sound (Prf.andE₂ (.andE₂ all)) e env
  change termValue (pmul p (succ d) (fullWord p a A) (fullWord p b B)) e =
    termValue (fullWord p d W) e at prod
  rw [← bdeg]
  refine ⟨had, termValue B e, bw, ?_⟩
  ext i
  by_cases hi : i ≤ termValue d e
  · have left := read_full_monic_coefficient p d W e prime.one_lt (by rw [eval_pw]; exact hW) i
    have right := monic_word_product_at p a A b B d e prime.one_lt hA bw i hi
    rw [read_coef _ _ _ _ prime.pos, prod] at right
    rw [read_coef _ _ _ _ prime.pos] at left
    exact left.symm.trans right
  · have high : termValue d e < i := Nat.lt_of_not_ge hi
    rw [coeff_eq_zero_of_natDegree_lt (by simpa only [residue_monic_polynomial_natDegree] using high),
      coeff_eq_zero_of_natDegree_lt]
    rw [(residue_monic_polynomial_monic _ _).natDegree_mul (residue_monic_polynomial_monic _ _),
      residue_monic_polynomial_natDegree, residue_monic_polynomial_natDegree, bdeg, Nat.add_sub_of_le had]
    exact high

/-- Any factorization into the two bounded monic words is accepted
by the same packet test. -/
theorem divides_of_monic_factor (p a A d W B : PTm k) (e : Fin k → ℕ)
    [Fact (termValue p e).Prime]
    (had : termValue a e ≤ termValue d e)
    (hA : termValue A e < (termValue p e)^termValue a e)
    (hW : termValue W e < (termValue p e)^termValue d e)
    (hB : termValue B e < (termValue p e)^(termValue d e-termValue a e))
    (hprod : residueMonicPolynomial (termValue p e) (termValue d e) (termValue W e) =
      residueMonicPolynomial (termValue p e) (termValue a e) (termValue A e) *
      residueMonicPolynomial (termValue p e) (termValue d e-termValue a e) (termValue B e)) :
    termValue (app PacketPolynomial.divides (five p a A d W)) e = 1 := by
  have prime : (termValue p e).Prime := Fact.out
  let b := monus d a
  let prod := pmul p (succ d) (fullWord p a A) (fullWord p b B)
  have hb : termValue B e < (termValue p e)^termValue b e := by
    rw [show termValue b e = _ from eval_monus d a e]
    exact hB
  have p1 := (holds_le one p e).2 (by rw [show termValue (one : PTm k) e = 1 from eval_numeral 1 e]; exact prime.pos)
  have bound : termValue prod e < (termValue p e)^(termValue d e+1) := by
    simpa only [eval_pw, eval_succ] using (holds_lt prod (pw p (succ d)) e).1
      (naturalTerms_sound (pmul_lt (Γ := [le one p]) p (succ d) (fullWord p a A) (fullWord p b B)
        Prf.hyp0) e (by simp [p1]))
  have equal : termValue prod e = termValue (fullWord p d W) e := by
    apply word_eq_of_digits prime.pos bound (full_word_bound p d W e prime.one_lt hW)
    intro i
    have left := read_full_monic_coefficient p d W e prime.one_lt (by rw [eval_pw]; exact hW) i.val
    have right := monic_word_product_at p a A b B d e prime.one_lt hA hb i.val
      (Nat.le_of_lt_succ i.isLt)
    rw [read_coef _ _ _ _ prime.pos, eval_numeral] at left right
    change _ = (_ * residueMonicPolynomial _ (termValue b e) _).coeff _ at right
    rw [show termValue b e = _ from eval_monus d a e] at right
    have h := left.trans ((congrArg (fun F : (ZMod (termValue p e))[X] ↦ F.coeff i.val) hprod).trans right.symm)
    have read := congrArg ZMod.val h
    rw [ZMod.val_cast_of_lt (Nat.mod_lt _ prime.pos), ZMod.val_cast_of_lt (Nat.mod_lt _ prime.pos)] at read
    exact read.symm
  let Δ := [prod ≐ fullWord p d W, lt d (succ d), le a d, lt W (pw p d),
    lt B (pw p b), lt A (pw p a), le (num 2) p]
  have p2 := (holds_le (num 2) p e).2 (by rw [eval_numeral]; exact prime.two_le)
  have av := (holds_lt A (pw p a) e).2 (by rw [eval_pw]; exact hA)
  have bv := (holds_lt B (pw p b) e).2 (by rw [eval_pw]; exact hb)
  have wv := (holds_lt W (pw p d) e).2 (by rw [eval_pw]; exact hW)
  have adv := (holds_le a d e).2 had
  have dsv := (holds_lt d (succ d) e).2 (by rw [eval_succ]; exact Nat.lt_succ_self _)
  have eqv : naturalTerms.Holds (prod ≐ fullWord p d W) e := equal
  have proof := divides_of_word (Γ := Δ) (p := p) (e := a) (a := A) (d := d)
    (w := W) (b := B) (N := succ d) Prf.hyp0.wk.wk.wk.wk.wk.wk Prf.hyp0.wk.wk.wk.wk.wk
    Prf.hyp0.wk.wk.wk.wk Prf.hyp0.wk.wk.wk Prf.hyp0.wk.wk Prf.hyp0.wk Prf.hyp0
  have h := naturalTerms_sound proof e (by simp [Δ, p2, av, bv, wv, adv, dsv, eqv])
  exact h.trans (eval_numeral 1 e)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMonicDivisibilityReading
