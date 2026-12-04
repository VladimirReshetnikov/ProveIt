import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Bounds.ProductTest
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Polynomials.PolyStep
import IPRADerivations.Core.EuclidLemma

/-!
# GRH in iPRA, step 33: the packet's prime test is primality

The packet tests primality by trial division,

    primeCode(p) = [2 ≤ p] · allTo_{i < p − 2} [[p mod (i + 2) = 0] = 0],

and the endpoint carries the premise `primeCode(p) ≥ 1` (`GRH/Arithmetic/Polynomials/DegreeReduction.primeTest`). This module
reads it as the library's predicate `Primes.prime` (`prime_of_test`): `2 ≤ p`, and no `d` with
`2 ≤ d < p` divides `p`. The reading uses `GRH/Certificates/Reports/BoundedTests.all_elim` at the scan index `d − 2`.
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
  let I : Fm PTm ((k + 1) + 1) := le (var 0) (succ zero)
  have h := agg_mul_ind (Γ := Γ) .everyBit body w J
    (sg (bodyAt body (var 0) (fun i => Syn.shift (w i)))) (agg_zero_everyBit body w)
    (agg_all_succ body (var 0) _) I (le_QF _ _)
    (by
      simp only [I, subst_le, Syn.subst_var, Syn.up_zero, ConciseIPRA.PTm.subst_succ,
        ConciseIPRA.PTm.subst_zero, Syn.inst_zero]
      exact le_refl _)
    (by
      simp only [I, subst_le, Syn.subst_var, Syn.up_zero, ConciseIPRA.PTm.subst_succ,
        ConciseIPRA.PTm.subst_zero, Syn.inst_zero]
      exact le_congr (.eqRefl _) (one_mul _) (Common.mul_le_mul Prf.hyp1 (Common.sg_le_one _)))
  simpa only [I, subst_le, Syn.subst_var, Syn.up_zero, ConciseIPRA.PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero, Syn.inst_zero] using h

/-- Each factor of a positive product is positive. -/
theorem one_le_left {x y : PTm k} (h : Γ ⊢[PRAAx] le (succ zero) (x * y)) : Γ ⊢[PRAAx] le (succ zero) x :=
  (mul_pos_elim h).andE₁

theorem one_le_right {x y : PTm k} (h : Γ ⊢[PRAAx] le (succ zero) (x * y)) : Γ ⊢[PRAAx] le (succ zero) y :=
  (mul_pos_elim h).andE₂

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

/-- A nonzero remainder makes the inner equality bit `0`. -/
theorem zbit_zero_of_ne {x : PTm k} (h : Γ ⊢[PRAAx] neg (x ≐ zero)) : Γ ⊢[PRAAx] zbit x ≐ zero :=
  (congrMul (leBit_of_lt (Order.lt_of_le_of_ne (zero_le x) (Order.ne_symm h))) (.eqRefl _)).eqTrans (zero_mul _)

/-- A trial-division row is positive exactly when its divisor leaves a nonzero remainder. -/
theorem prime_row_spec (i : PTm k) (w : Fin 1 → PTm k) :
    Γ ⊢[PRAAx] Fm.iff (le (succ zero) (bodyAt primeBody i w)) (neg (rem (w 0) (i + num 2) ≐ zero)) := by
  have hread : Γ ⊢[PRAAx] bodyAt primeBody i w ≐ zbit (zbit (pmod (w 0) (i + num 2))) := readPrimeRow i w
  have e := pmod_eq_rem (Γ := Γ) (w 0) (i + num 2) (le_trans le_one_two (le_add_left _ _))
  refine .iffI (.impI ?_) (.impI ?_)
  · have hp := zbit_ne (le_congr (.eqRefl _) hread.wk Prf.hyp0)
    exact .impI (.impE hp.wk (e.wk.wk.eqTrans Prf.hyp0))
  · have hn : neg (rem (w 0) (i + num 2) ≐ zero) :: Γ ⊢[PRAAx] neg (pmod (w 0) (i + num 2) ≐ zero) :=
      .impI (.impE Prf.hyp1 (e.wk.wk.eqSymm.eqTrans Prf.hyp0))
    exact one_le_of_eq_one (hread.wk.eqTrans (eqBit_of_eq (zbit_zero_of_ne hn)))

/-- Translation by two identifies the scan indices with the candidate divisors below `p`. -/
theorem prime_scan_bound (i p : PTm k) (hp : Γ ⊢[PRAAx] le (num 2) p) :
    Γ ⊢[PRAAx] Fm.iff (lt i (monus p (num 2))) (lt (i + num 2) p) := by
  have e := (add_comm (Γ := Γ) (monus p (num 2)) (num 2)).eqTrans (eq_add_of_le hp).eqSymm
  refine .iffI (.impI ?_) (.impI ?_)
  · exact le_congr (succ_add i (num 2)) e.wk (Common.add_le_add Prf.hyp0 (le_refl _))
  · exact le_of_add_le_add_right (le_congr (succ_add i (num 2)).eqSymm e.wk.eqSymm Prf.hyp0)

/-- A positive test: `2 ≤ p` and the trial-division scan is `1`. -/
theorem test_facts {p : PTm k} (hpc : Γ ⊢[PRAAx] le (succ zero) (ap1 primeCode p)) :
    Γ ⊢[PRAAx] le (num 2) p ⋏ (aggAt .everyBit primeBody (monus p (num 2)) ![p] ≐ succ zero) := by
  have hprod := le_congr (.eqRefl _) (readPrimeCode p) hpc
  have factors := mul_pos_elim hprod
  exact .andI (le_of_leBit_pos factors.andE₁) (le_antisymm (every_le_one _ _ _) factors.andE₂)

/-- A positive test excludes each divisor `2 ≤ d < p`. -/
theorem no_div_of_test {p d : PTm k} (hpc : Γ ⊢[PRAAx] le (succ zero) (ap1 primeCode p))
    (h2d : Γ ⊢[PRAAx] le (num 2) d) (hdp : Γ ⊢[PRAAx] lt d p) : Γ ⊢[PRAAx] neg (dvd d p) := by
  let i := monus d (num 2)
  have hf := test_facts hpc
  have hd : Γ ⊢[PRAAx] i + num 2 ≐ d := (add_comm _ _).eqTrans (eq_add_of_le h2d).eqSymm
  have hi := Prf.iffMpr (prime_scan_bound i p hf.andE₁) (lt_congr hd.eqSymm (.eqRefl _) hdp)
  have hb := all_elim primeBody ![p] hf.andE₂ hi
  have hne := Prf.iffMp (prime_row_spec i ![p]) hb
  exact .impI (.impE hne.wk ((congrAp2 remF (.eqRefl _) hd).wk.eqTrans Prf.hyp0))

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
