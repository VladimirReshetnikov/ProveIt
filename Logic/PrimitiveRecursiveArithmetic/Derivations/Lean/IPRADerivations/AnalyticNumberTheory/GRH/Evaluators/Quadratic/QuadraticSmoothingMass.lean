import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RealCharSmoothingMass

/-!
# The exact mass of the quadratic square weight

The GRH translation computes the square mass by the second and fourth power sums.
Here a single polynomial recurrence gives the same identity for the actual
truncated-subtraction weight, and its coarse lower bound applies to the signed divisor sum.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra exports

variable {k : Nat} {Γ : List (Fm PTm k)}

private abbrev square (n : PTm k) : PTm k := n * n
private abbrev cube (n : PTm k) : PTm k := square n * n
private abbrev fourth (n : PTm k) : PTm k := square (square n)

private abbrev mass (m X z : PTm k) : PTm k :=
  ap2 (sumF (squareValues smoothingWeightBody)) m (pairT X z)

private abbrev massPolynomial (m X z : PTm k) : Fm PTm k :=
  num 30 * mass m X z + num 10 * X * m * succ m * succ (two * m) + m ≐
    num 30 * m * square X + num 6 * fourth m * m + num 15 * fourth m + num 10 * cube m

local notation "𝔞" a:max => Groth.ι (Q.mk _ a)

private theorem mass_sum_succ (m X z : PTm k) :
    Γ ⊢[PRAAx] mass (succ m) X z ≐ mass m X z + square (monus X (square (succ m))) := by
  refine (sum_succ' _ _ _).eqTrans (congrAdd (.eqRefl _) ?_)
  rw [inst_square_values]
  exact smoothing_weight_at _ _ _

private theorem mass_polynomial_step {m X z : PTm k}
    (h : Γ ⊢[PRAAx] massPolynomial m X z) (hX : Γ ⊢[PRAAx] le (square (succ m)) X) :
    Γ ⊢[PRAAx] massPolynomial (succ m) X z := by
  have e := natEq (eq_add_of_le hX)
  have hs := natEq (mass_sum_succ (Γ := Γ) m X z)
  have ih := natEq h
  ipra_lc [massPolynomial, cube, fourth, square] ih + 30 * hs -
    30 * (𝔞 (monus X (square (succ m))) + 𝔞 X - 𝔞 (square (succ m))) * e

private theorem subst_mass_polynomial {m : Nat} (σ : Fin k → PTm m) (N X z : PTm k) :
    (massPolynomial N X z).subst σ = massPolynomial (Syn.subst σ N) (Syn.subst σ X) (Syn.subst σ z) := by
  simp only [massPolynomial, mass, cube, fourth, square, Fm.subst_eq, subst_ap2, subst_pairT,
    PTm.subst_mul, PTm.subst_add, PTm.subst_num, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

/-- The exact quadratic square mass, with denominator `30` cleared. -/
theorem quadratic_square_mass_exact (N z : PTm k) :
    Γ ⊢[PRAAx] num 30 * mass N (square N) z + num 15 * fourth N + N ≐ num 16 * fourth N * N := by
  let P : Fm PTm (k + 1) := massPolynomial (var 0) (square (Syn.shift N)) (Syn.shift z)
  have h : Γ ⊢[PRAAx] P.subst (Syn.inst N) := by
    refine qfIndUpTo N (P := P) trivial ?_ ?_
    · simp only [P, subst_mass_polynomial, square, PTm.subst_mul, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
      have hs := natEq (sum_zero (Γ := Γ) (squareValues smoothingWeightBody) (pairT (square N) z))
      ipra_lc [massPolynomial, mass, cube, fourth, square] 30 * hs
    · simp only [P, subst_mass_polynomial, square, PTm.subst_mul, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      exact .impI (mass_polynomial_step Prf.hyp1 (sq_le_sq Prf.hyp0))
  have hp : Γ ⊢[PRAAx] massPolynomial N (square N) z := by
    simpa only [P, subst_mass_polynomial, square, PTm.subst_mul, Syn.subst_var, Syn.inst_zero,
      Syn.subst_inst_shift] using h
  ipra_lc [massPolynomial, mass, cube, fourth, square] natEq hp

/-- For a positive cutoff, twice the square mass is at least `(N−1)N^4`. -/
theorem quadratic_square_mass_lower {N : PTm k} (hn : Γ ⊢[PRAAx] le one N) (z : PTm k) :
    Γ ⊢[PRAAx] le (pred N * fourth N) (two * mass N (square N) z) := by
  let L := pred N * fourth N
  let R := two * mass N (square N) z
  have hN₂ := Common.one_le_mul N N hn hn
  have hN₄ := Common.one_le_mul (square N) (square N) hN₂ hN₂
  have hEq : Γ ⊢[PRAAx] num 30 * R ≐
      num 30 * L + two * N * monus (fourth N) one := by
    have e := natEq (quadratic_square_mass_exact (Γ := Γ) N z)
    have h₁ := natEq (Common.pos_of_one_le hn)
    have h₂ := natEq (eq_add_of_le hN₄)
    ipra_lc [L, R, mass, fourth, square] 2 * e + 30 * 𝔞 (fourth N) * h₁ + 2 * 𝔞 N * h₂
  have hl := le_of_eq_add hEq
  refine .orE (lt_or_le R L) ?_ Prf.hyp0
  exact le_lt_absurd _ hl.wk (Order.mul_lt_mul_left (Common.one_le_succ (num 29)) Prf.hyp0)

/-- The coarse square mass bound for the actual signed smoothed divisor sum. -/
theorem real_char_smoothed_mass_lower (χp χm : PTm 2) {q t N : PTm k}
    (hq : Γ ⊢[PRAAx] le one q)
    (hp : Γ ⊢[PRAAx] realCharMulP χp χm q t)
    (hm : Γ ⊢[PRAAx] realCharMulM χp χm q t)
    (hb : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶
      le (inst2 χp (var 0) (Syn.shift t) + inst2 χm (var 0) (Syn.shift t)) one))
    (h1P : Γ ⊢[PRAAx] inst2 χp (rem one q) t ≐ one)
    (h1M : Γ ⊢[PRAAx] inst2 χm (rem one q) t ≐ zero)
    (hn : Γ ⊢[PRAAx] le one N) :
    let z := pairT (square N) (pairT q t)
    Γ ⊢[PRAAx] zle (ZT.ofNat (pred N * fourth N))
      (ZT.natLit 2 * ((smoothedDivisorBody (realCharDivisorBody χp χm)).sum (succ (square N)) z)) := by
  let L := pred N * fourth N
  let R := mass N (square N) (pairT q t)
  let sum := (smoothedDivisorBody (realCharDivisorBody χp χm)).sum (succ (square N))
    (pairT (square N) (pairT q t))
  let lower : ZT k := ZT.ofNat R
  let d := monus (sum.pos + lower.neg) (lower.pos + sum.neg)
  let r := monus (two * R) L
  have hMass : Γ ⊢[PRAAx] zle lower sum :=
    real_char_smoothed_square_mass χp χm hq hp hm hb h1P h1M N
  have hAmount : Γ ⊢[PRAAx] le L (two * R) := quadratic_square_mass_lower hn (pairT q t)
  have e := zle_toZ hMass
  rw [ZT.toZ_ofNat] at e
  have tw : Groth.ι (Q.mk Γ (two : PTm k)) = 2 := by
    simp [two]
    norm_num
  have e' := natEq (eq_add_of_le hAmount)
  change 𝔞 (two * R) = 𝔞 (L + r) at e'
  rw [Q.mk_mul, map_mul, tw, Q.mk_add, map_add] at e'
  have hw : Groth.ι (Q.mk Γ (r + two * d)) = 𝔞 r + 2 * 𝔞 d := by
    rw [Q.mk_add, map_add, Q.mk_mul, map_mul, tw]
  refine zle_of_toZ (r + two * d) ?_
  rw [ZT.toZ_ofNat, ZT.toZ_mul, ZT.toZ_natLit, hw]
  linear_combination 2 * e - e'

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
