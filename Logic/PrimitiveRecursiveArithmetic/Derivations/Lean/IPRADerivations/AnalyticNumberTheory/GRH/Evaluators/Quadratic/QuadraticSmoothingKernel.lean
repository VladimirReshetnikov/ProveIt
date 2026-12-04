import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RealCharSmoothingConvolution

/-!
# Exact arithmetic of the quadratic smoothing kernel

The divided cutoff gives the number of terms of the kernel. Expanding its quadratic
weight gives a bounded natural remainder. Multiplying it by the exact factorial quotient
supplies the nonnegative error weight for the finite reciprocal sum.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra exports
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_of_dvd')

variable {k : Nat} {Γ : List (Fm PTm k)}

private abbrev square (n : PTm k) : PTm k := n * n
private abbrev cube (n : PTm k) : PTm k := square n * n
private abbrev kernelSum (h b X z : PTm k) : PTm k :=
  ap2 (sumF (multipleWeight smoothingWeightBody)) h (pairT b (pairT X z))

private abbrev kernelPolynomial (h b X z : PTm k) : Fm PTm k :=
  num 6 * kernelSum h b X z + num 6 * X * b * h * succ h ≐
    num 6 * h * square X + square b * h * succ h * succ (two * h)

local notation "𝔞" a:max => Groth.ι (Q.mk _ a)

private theorem kernel_sum_succ (h b X z : PTm k) :
    Γ ⊢[PRAAx] kernelSum (succ h) b X z ≐ kernelSum h b X z +
      square (monus X (b * succ h)) :=
  (sum_succ' _ _ _).eqTrans (congrAdd (.eqRefl _) (quadratic_kernel_term h b X z))

private theorem kernel_poly_step {h b X z : PTm k} (hi : Γ ⊢[PRAAx] kernelPolynomial h b X z)
    (hX : Γ ⊢[PRAAx] le (b * succ h) X) : Γ ⊢[PRAAx] kernelPolynomial (succ h) b X z := by
  have e := natEq (eq_add_of_le hX)
  have hs := natEq (kernel_sum_succ (Γ := Γ) h b X z)
  ipra_lc [kernelPolynomial, kernelSum, square] natEq hi + 6 * hs -
    6 * (𝔞 (monus X (b * succ h)) + 𝔞 X - 𝔞 (b * succ h)) * e

private theorem subst_kernel_poly {m : Nat} (σ : Fin k → PTm m) (h b X z : PTm k) :
    (kernelPolynomial h b X z).subst σ =
      kernelPolynomial (Syn.subst σ h) (Syn.subst σ b) (Syn.subst σ X) (Syn.subst σ z) := by
  simp only [kernelPolynomial, kernelSum, square, Fm.subst_eq, subst_ap2, subst_pairT, PTm.subst_mul,
    PTm.subst_add, PTm.subst_num, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

/-- The exact kernel polynomial on the strip with `h = ⌊X/b⌋`. -/
theorem quadratic_kernel_polynomial {b X : PTm k} (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) (z : PTm k) :
    let h := quo X b
    Γ ⊢[PRAAx] num 6 * quadraticSmoothingKernel b X z + num 6 * X * b * h * succ h ≐
      num 6 * h * square X + square b * h * succ h * succ (two * h) := by
  let h := quo X b
  let P : Fm PTm (k + 1) := kernelPolynomial (var 0) (Syn.shift b) (Syn.shift X) (Syn.shift z)
  have hp : Γ ⊢[PRAAx] P.subst (Syn.inst h) := by
    refine qfIndUpTo h (P := P) trivial ?_ ?_
    · simp only [P, subst_kernel_poly, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
      have hs := natEq (sum_zero (Γ := Γ) (multipleWeight smoothingWeightBody) (pairT b (pairT X z)))
      ipra_lc [kernelPolynomial, kernelSum, square] 6 * hs
    · simp only [P, subst_kernel_poly, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      refine .impI ?_
      have hb' := Common.pos_shift hb
      have e : Syn.shift h = quo (Syn.shift X) (Syn.shift b) := by simp [h, Syn.shift]
      let C := lt (var 0) (Syn.shift h) :: P :: Γ.map Fm.shift
      have hEq : C ⊢[PRAAx] Syn.shift h ≐ quo (Syn.shift X) (Syn.shift b) := by
        rw [e]
        exact .eqRefl _
      have ha : C ⊢[PRAAx] le (Syn.shift b * succ (var 0)) (Syn.shift X) :=
        le_trans (mul_le_mul_left _ (le_congr (.eqRefl _) hEq Prf.hyp0))
          (Division.mul_quo_le hb'.wk.wk)
      exact kernel_poly_step Prf.hyp1 ha
  change Γ ⊢[PRAAx] kernelPolynomial h b X z
  simpa only [P, subst_kernel_poly, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using hp

/-- A nonnegative numerator for the negative smoothing error, before dividing by `b`. -/
def quadraticSmoothingRemainder (b X z : PTm k) : PTm k :=
  monus (two * cube X) (num 6 * b * quadraticSmoothingKernel b X z)

private theorem predecessor_product (h : PTm k) :
    Γ ⊢[PRAAx] square h ≐ h * succ (pred h) := by
  refine .orE (zero_or_succ h) ?_ ?_
  · exact (mul_eq_zero_of_left Prf.hyp0).eqTrans (mul_eq_zero_of_left Prf.hyp0).eqSymm
  · exact congrMul (.eqRefl _) Prf.hyp0

/-- The kernel remainder has an exact quotient--remainder expression with nonnegative terms. -/
theorem quadratic_remainder_expansion {b X : PTm k} (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) (z : PTm k) :
    let h := quo X b
    let r := rem X b
    Γ ⊢[PRAAx] two * cube X ≐ num 6 * b * quadraticSmoothingKernel b X z +
      (cube b * h * (two * h + pred h) + num 6 * square b * h * r + two * cube r) := by
  let h := quo X b
  let r := rem X b
  let s := b * h + r
  have e := natEq (div_mod_at (x := X) hb).andE₁
  have p := natEq (predecessor_product (Γ := Γ) h)
  have hK := natEq (quadratic_kernel_polynomial (X := X) hb z)
  ipra_lc [cube, square, h, r, s] - 𝔞 b * hK +
    (2 * (𝔞 (square X) + 𝔞 X * 𝔞 s + 𝔞 (square s)) +
      6 * 𝔞 (square b) * 𝔞 h * 𝔞 (succ h) - 6 * 𝔞 b * 𝔞 h * (𝔞 X + 𝔞 s)) * e +
    𝔞 (cube b) * p

/-- The remainder is exact and is at most the numerator corresponding to error `1/2`. -/
theorem quadratic_remainder_bounds {b X : PTm k} (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) (z : PTm k) :
    let R := quadraticSmoothingRemainder b X z
    Γ ⊢[PRAAx] (two * cube X ≐ num 6 * b * quadraticSmoothingKernel b X z + R) ⋏
      le R (num 3 * b * square X) := by
  let h := quo X b
  let r := rem X b
  let s := b * h + r
  let R := quadraticSmoothingRemainder b X z
  have expand := quadratic_remainder_expansion (X := X) hb z
  have hR := Common.monus_of_eq expand
  refine .andI (expand.eqTrans (congrAdd (.eqRefl _) hR.eqSymm)) ?_
  have div := div_mod_at (x := X) hb
  have e := natEq div.andE₁
  have p := natEq (predecessor_product (Γ := Γ) h)
  have er := natEq (eq_add_of_le (le_of_lt div.andE₂))
  refine le_of_eq_add (d := cube b * h + square r * (b + two * monus b r)) ?_
  ipra_lc [R, quadraticSmoothingRemainder, cube, square, h, r, s] 3 * 𝔞 b * (𝔞 X + 𝔞 s) * e +
    𝔞 (cube b) * p + 2 * 𝔞 (square r) * er - natEq hR

/-- The natural error weight after multiplying by the common factorial denominator. -/
def quadraticSmoothingError (b X Y z : PTm k) : PTm k :=
  quo (fact Y) b * quadraticSmoothingRemainder b X z

/-- Clear the reciprocal denominator without dropping the sign of the kernel error. -/
theorem quadratic_smoothing_error_bounds {b X Y : PTm k}
    (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) (hbY : Γ ⊢[PRAAx] le b Y) (z : PTm k) :
    let E := quadraticSmoothingError b X Y z
    Γ ⊢[PRAAx] (two * cube X * quo (fact Y) b ≐ num 6 * fact Y * quadraticSmoothingKernel b X z + E) ⋏
      le E (num 3 * fact Y * square X) := by
  have hF := eq_of_dvd' hb (dvd_congr_left hb.eqSymm (Primes.dvd_fact (le_congr hb (.eqRefl _) hbY)))
  have hR := quadratic_remainder_bounds (X := X) hb z
  refine .andI ?_ ?_
  · ipra_lc [quadraticSmoothingError, cube, square] 𝔞 (quo (fact Y) b) * natEq hR.andE₁ -
      6 * 𝔞 (quadraticSmoothingKernel b X z) * natEq hF
  · have he : Γ ⊢[PRAAx] quo (fact Y) b * (num 3 * b * square X) ≐ num 3 * fact Y * square X := by
      ipra_lc [square] -3 * 𝔞 (square X) * natEq hF
    exact le_congr (.eqRefl _) he (mul_le_mul_left _ hR.andE₂)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
