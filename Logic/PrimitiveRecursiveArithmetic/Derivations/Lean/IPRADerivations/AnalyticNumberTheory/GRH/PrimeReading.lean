import IPRADerivations.AnalyticNumberTheory.GRH.ProductTest
import IPRADerivations.AnalyticNumberTheory.GRH.PolyStep
import IPRADerivations.Core.EuclidLemma

/-!
# GRH in iPRA, step 33: the packet's prime test is primality

The packet tests primality by trial division,

    primeCode(p) = [2 ≤ p] · allTo_{i < p − 2} [[p mod (i + 2) = 0] = 0],

and the endpoint carries the premise `primeCode(p) ≥ 1` (`GRH/DegreeReduction.primeTest`). This module
reads it as the library's predicate `Primes.prime` (`prime_of_test`): `2 ≤ p`, and no `d` with
`2 ≤ d < p` divides `p`. The reading uses `GRH/BoundedTests.all_elim` at the scan index `d − 2`.
The `allTo` aggregate is a product of signs, so it is at most `1` (`every_le_one`). A positive test
therefore makes it exactly `1`.

The addendum's part 5 (`field/PrimeField.lean`, `properDivisorRejected`, `commonDivisorOne`) proves the
same exclusion with its own standalone reading layer.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)
open scoped Fm
open scoped LeanProofs.IPRA.Atoms
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num pred)
open LeanProofs.ConciseIPRA.Syn (var)

variable {k : Nat} {Γ : List (Fm PTm k)} {ctx : List String}

/-! ## The universal test is a bit -/

/-- `allTo_{i < J} body(i) ≤ 1`. -/
theorem every_le_one {name : String} (body : E (name :: ctx)) (w : Fin ctx.length → PTm k) (J : PTm k) :
    Γ ⊢[PRAAx] le (aggAt .everyBit body J w) (succ zero) := by
  let ws : Fin ctx.length → PTm (k + 1) := fun l => Syn.shift (w l)
  let P : Fm PTm (k + 1) := le (aggAt .everyBit body (var 0) ws) (succ zero)
  have base : Γ ⊢[PRAAx] P.subst (Syn.inst zero) := by
    simp only [P, ws, aggAt, Fm.subst_eq, subst_le, subst_cases_app, ConciseIPRA.PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
    exact le_congr (agg_zero_everyBit body w).eqSymm (.eqRefl _) (le_refl _)
  have step : P :: Γ.map Fm.shift ⊢[PRAAx]
      lt (var 0) (Syn.shift J) ⟶ P.subst (Syn.repl (succ (var 0))) := by
    simp only [P, ws, aggAt, Fm.subst_eq, subst_le, subst_cases_app, ConciseIPRA.PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
    refine .impI ?_
    have ih : (lt (var 0) (Syn.shift J) :: P :: Γ.map Fm.shift) ⊢[PRAAx]
        le (aggAt .everyBit body (var 0) ws) (succ zero) := Prf.hyp1
    exact le_congr (agg_all_succ body (var 0) ws).eqSymm (one_mul _)
      (Common.mul_le_mul ih (Common.sg_le_one _))
  have h := qfIndAtMost (P := P) (le_refl J) trivial base step
  simp only [P, ws, aggAt, Fm.subst_eq, subst_le, subst_cases_app, ConciseIPRA.PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at h
  exact h

/-- Each factor of a positive product is positive. -/
theorem one_le_left {x y : PTm k} (h : Γ ⊢[PRAAx] le (succ zero) (x * y)) : Γ ⊢[PRAAx] le (succ zero) x := by
  refine .orE (zero_or_succ x) ?_ ?_
  · exact lt_zero_absurd _ (le_congr (.eqRefl _) ((congrMul Prf.hyp0 (.eqRefl _)).eqTrans (zero_mul _)) h.wk)
  · exact le_congr (.eqRefl _) Prf.hyp0.eqSymm (Order.succ_le_succ (zero_le _))

theorem one_le_right {x y : PTm k} (h : Γ ⊢[PRAAx] le (succ zero) (x * y)) : Γ ⊢[PRAAx] le (succ zero) y :=
  one_le_left (le_congr (.eqRefl _) (mul_comm _ _) h)

/-! ## Reading the test -/

/-- The scan row of the prime test, `[[p mod (i + 2) = 0] = 0]`. -/
abbrev primeBody : E ["i", "p"] := eqB (eqB (modE (v "p") (v "i" + 2)) 0) 0

/-- `[x = 0]` as the packet's equality bit. -/
abbrev zbit (x : PTm k) : PTm k := leBit x (num 0) * leBit (num 0) x

theorem readPrimeCode (p : PTm k) :
    Γ ⊢[PRAAx] ap1 primeCode p ≐ leBit (num 2) p * aggAt .everyBit primeBody (monus p (num 2)) ![p] :=
  readMul (readLeB (readNum _ _) (readVar _ _))
    (readAgg .everyBit "i" primeBody (readSub (readVar _ _) (readNum _ _)))

/-- The scan row of the prime test, for any one-entry environment. -/
theorem readPrimeRow (i : PTm k) (w : Fin 1 → PTm k) :
    Γ ⊢[PRAAx] bodyAt primeBody i w ≐ zbit (zbit (pmod (w 0) (i + num 2))) :=
  readEqB (readEqB (readModE (readVar _ _) (readAdd (readVar _ _) (readNum _ _))) (readNum _ _)) (readNum _ _)

theorem readPrimeBody (i p : PTm k) :
    Γ ⊢[PRAAx] bodyAt primeBody i ![p] ≐ zbit (zbit (pmod p (i + num 2))) :=
  readPrimeRow i ![p]

/-- A positive row: the tested remainder is not `0`. -/
theorem zbit_ne {x : PTm k} (h : Γ ⊢[PRAAx] le (succ zero) (zbit (zbit x))) : Γ ⊢[PRAAx] neg (x ≐ num 0) := by
  have hz : Γ ⊢[PRAAx] zbit x ≐ num 0 := eq_of_eqBit h
  exact .impI (succ_ne_zero' Fm.bot ((eqBit_of_eq Prf.hyp0).eqSymm.eqTrans hz.wk))

/-- A positive test: `2 ≤ p` and the trial-division scan is `1`. -/
theorem test_facts {p : PTm k} (hpc : Γ ⊢[PRAAx] le (succ zero) (ap1 primeCode p)) :
    Γ ⊢[PRAAx] le (num 2) p ⋏ (aggAt .everyBit primeBody (monus p (num 2)) ![p] ≐ succ zero) := by
  have hprod := le_congr (.eqRefl _) (readPrimeCode p) hpc
  have h2 : Γ ⊢[PRAAx] le (num 2) p := by
    refine .orE (lt_or_le p (num 2)) ?_ Prf.hyp0
    exact lt_zero_absurd _ (le_congr (.eqRefl _) (leBit_of_lt Prf.hyp0) (one_le_left hprod).wk)
  exact .andI h2 (le_antisymm (every_le_one _ _ _) (one_le_right hprod))

/-- A positive test excludes each divisor `2 ≤ d < p`. -/
theorem no_div_of_test {p d : PTm k} (hpc : Γ ⊢[PRAAx] le (succ zero) (ap1 primeCode p))
    (h2d : Γ ⊢[PRAAx] le (num 2) d) (hdp : Γ ⊢[PRAAx] lt d p) : Γ ⊢[PRAAx] neg (dvd d p) := by
  have hf := test_facts hpc
  have e_d := eq_add_of_le h2d
  have e_p := eq_add_of_le (Prf.andE₁ hf)
  -- The scan index of `d` is `d − 2 < p − 2`.
  have hi : Γ ⊢[PRAAx] lt (monus d (num 2)) (monus p (num 2)) := by
    show Γ ⊢[PRAAx] le (succ (monus d (num 2))) (monus p (num 2))
    ipra_le sl hdp with natEq e_d - natEq e_p
  have hb := all_elim primeBody ![p] (Prf.andE₂ hf) hi
  have hM := zbit_ne (le_congr (.eqRefl _) (readPrimeBody _ p) hb)
  have hd : Γ ⊢[PRAAx] monus d (num 2) + num 2 ≐ d := (add_comm _ _).eqTrans e_d.eqSymm
  have hpos : Γ ⊢[PRAAx] le (succ zero) (monus d (num 2) + num 2) := by ipra_le 𝔞 (monus d (num 2)) + 1
  have hr : Γ ⊢[PRAAx] pmod p (monus d (num 2) + num 2) ≐ rem p d :=
    (pmod_eq_rem _ _ hpos).eqTrans (congrAp2 remF (.eqRefl _) hd)
  exact .impI (.impE hM.wk (hr.wk.eqTrans Prf.hyp0))

theorem shf_ap1 (f : PR 1) (a : PTm k) : Syn.shift (ap1 f a) = ap1 f (Syn.shift a) := subst_ap1 _ _ _

theorem shift_prime {p : PTm k} (hpc : Γ ⊢[PRAAx] le (succ zero) (ap1 primeCode p)) :
    Γ.map Fm.shift ⊢[PRAAx] le (succ zero) (ap1 primeCode (Syn.shift p)) := by
  simpa only [shf_ap1] using Order.shift_one_le hpc

/-- The packet's positive prime test gives the library's `prime`. -/
theorem prime_of_test {p : PTm k} (hpc : Γ ⊢[PRAAx] le (succ zero) (ap1 primeCode p)) :
    Γ ⊢[PRAAx] Primes.prime p := by
  refine .andI (Prf.andE₁ (test_facts hpc)) (.allI (.impI (.impI ?_)))
  exact no_div_of_test (shift_prime hpc).wk.wk Prf.hyp1 Prf.hyp0

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
