import IPRADerivations.AnalyticNumberTheory.GRH.InverseSearch
import IPRADerivations.AnalyticNumberTheory.PrimeGaps
import IPRADerivations.AnalyticNumberTheory.Fermat

/-!
# GRH in iPRA, step 43: every prime passes the packet's prime test

`GRH/PrimeReading.prime_of_test` reads a positive `primeCode(p)` as the library's `Primes.prime p`.
This module proves the converse (`test_of_prime`): for a prime `p`,

    primeCode(p) = [2 ≤ p] · allTo_{i < p − 2} [[p mod (i + 2) = 0] = 0] = 1.

The comparison bit is `1` because `2 ≤ p`; each scan row is `1` because `2 ≤ i + 2 < p` is not a
divisor (`PrimeGaps.prime_no_divisor`); the universal aggregate is then `1`
(`GRH/BoundedTests.all_intro`). Together with `prime_of_test`, the packet's test is exactly
primality (`test_iff_prime`), so the analytic route can read the compiled product `A_m` as a
product over the primes.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PacketLanguage (primeCode)
open PacketLanguage
open scoped Fm
open scoped LeanProofs.IPRA.Atoms
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num pred)
open LeanProofs.ConciseIPRA.Syn (var)

variable {k : Nat} {Γ : List (Fm PTm k)}

/-- The scan row of the prime test, for any one-entry environment. -/
theorem readPrimeRow (i : PTm k) (w : Fin 1 → PTm k) :
    Γ ⊢[PRAAx] bodyAt primeBody i w ≐ zbit (zbit (pmod (w 0) (i + num 2))) :=
  readEqB (readEqB (readModE (readVar _ _) (readAdd (readVar _ _) (readNum _ _))) (readNum _ _)) (readNum _ _)

/-- A nonzero remainder makes the inner equality bit `0`. -/
theorem zbit_zero_of_ne {x : PTm k} (h : Γ ⊢[PRAAx] neg (x ≐ zero)) : Γ ⊢[PRAAx] zbit x ≐ zero :=
  (congrMul (leBit_of_lt (one_le_of_ne h)) (.eqRefl _)).eqTrans (zero_mul _)

/-- A prime passes the packet's test. -/
theorem test_of_prime {p : PTm k} (hpr : Γ ⊢[PRAAx] Primes.prime p) :
    Γ ⊢[PRAAx] ap1 primeCode p ≐ succ zero := by
  have hp2 : Γ ⊢[PRAAx] le (num 2) p := Prf.andE₁ hpr
  have hlb : Γ ⊢[PRAAx] leBit (num 2) p ≐ succ zero := leBit_of_le hp2
  -- Each scan row `i < p − 2` tests the non-divisor `i + 2`.
  have hev : Γ ⊢[PRAAx] aggAt .everyBit primeBody (monus p (num 2)) ![p] ≐ succ zero := by
    refine all_intro primeBody ![p] (monus p (num 2)) ?_
    let Δ : List (Fm PTm (k + 1)) := lt (var 0) (Syn.shift (monus p (num 2))) :: Γ.map Fm.shift
    have hprs : Δ ⊢[PRAAx] Primes.prime (Syn.shift p) := (AnalyticNumberTheory.Fermat.prime_shift hpr).wk
    have hp2s : Δ ⊢[PRAAx] le (num 2) (Syn.shift p) := Prf.andE₁ hprs
    have hshm : Δ ⊢[PRAAx] Syn.shift (monus p (num 2)) ≐ monus (Syn.shift p) (num 2) := by
      rw [sh_monus, show Syn.shift (num 2 : PTm k) = num 2 by simp [Syn.shift]]
      exact .eqRefl _
    have hi : Δ ⊢[PRAAx] lt (var 0) (monus (Syn.shift p) (num 2)) := lt_congr (.eqRefl _) hshm Prf.hyp0
    have e := eq_add_of_le hp2s
    have hlt : Δ ⊢[PRAAx] lt (var 0 + num 2) (Syn.shift p) := by
      show Δ ⊢[PRAAx] le (succ (var 0 + num 2)) (Syn.shift p)
      ipra_le sl hi with natEq e
    have h2d : Δ ⊢[PRAAx] le (num 2) (var 0 + num 2) := le_add_left (num 2) (var 0)
    have hnd := AnalyticNumberTheory.PrimeGaps.prime_no_divisor hprs h2d hlt
    have hpos : Δ ⊢[PRAAx] le (succ zero) (var 0 + num 2) := by ipra_le 𝔞 (var 0) + 1
    have hne : Δ ⊢[PRAAx] neg (pmod (Syn.shift p) (var 0 + num 2) ≐ zero) :=
      .impI (.impE hnd.wk ((pmod_eq_rem _ _ hpos).wk.eqSymm.eqTrans Prf.hyp0))
    have hrow : Δ ⊢[PRAAx] zbit (zbit (pmod (Syn.shift p) (var 0 + num 2))) ≐ succ zero :=
      eqBit_of_eq (zbit_zero_of_ne hne)
    have hread := readPrimeRow (Γ := Δ) (var 0) (fun l => Syn.shift ((![p] : Fin 1 → PTm k) l))
    exact le_congr (.eqRefl _) (hread.eqTrans hrow).eqSymm (le_refl _)
  exact (readPrimeCode p).eqTrans ((congrMul hlb hev).eqTrans (one_mul _))

/-- The packet's prime test is exactly primality. -/
theorem test_iff_prime {p : PTm k} :
    ((Γ ⊢[PRAAx] le (succ zero) (ap1 primeCode p)) → (Γ ⊢[PRAAx] Primes.prime p)) ∧
      ((Γ ⊢[PRAAx] Primes.prime p) → (Γ ⊢[PRAAx] le (succ zero) (ap1 primeCode p))) :=
  ⟨prime_of_test, fun h => le_congr (.eqRefl _) (test_of_prime h).eqSymm (le_refl _)⟩

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
