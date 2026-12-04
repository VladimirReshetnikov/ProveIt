import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Residue.InverseSearch
import IPRADerivations.AnalyticNumberTheory.Primes.Counting.PrimeGaps
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Fermat

/-!
# GRH in iPRA, step 43: every prime passes the packet's prime test

`GRH/Primes/Bounds/PrimeReading.prime_of_test` reads a positive `primeCode(p)` as the library's `Primes.prime p`.
This module proves the converse (`test_of_prime`): for a prime `p`,

    primeCode(p) = [2 ≤ p] · allTo_{i < p − 2} [[p mod (i + 2) = 0] = 0] = 1.

The comparison bit is `1` because `2 ≤ p`; each scan row is `1` because `2 ≤ i + 2 < p` is not a
divisor (`PrimeGaps.prime_no_divisor`); the universal aggregate is then `1`
(`GRH/Certificates/Reports/BoundedTests.all_intro`). Together with `prime_of_test`, the packet's test is exactly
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
    have hshm : Δ ⊢[PRAAx] Syn.shift (monus p (num 2)) ≐ monus (Syn.shift p) (num 2) := by
      rw [sh_monus, show Syn.shift (num 2 : PTm k) = num 2 by simp [Syn.shift]]
      exact .eqRefl _
    have hi := lt_congr (.eqRefl (var 0)) hshm Prf.hyp0
    have hlt := Prf.iffMp (prime_scan_bound (var 0) (Syn.shift p) hprs.andE₁) hi
    have hnd := AnalyticNumberTheory.PrimeGaps.prime_no_divisor hprs (le_add_left (num 2) (var 0)) hlt
    exact Prf.iffMpr (prime_row_spec (var 0) (fun l => Syn.shift ((![p] : Fin 1 → PTm k) l))) hnd
  exact (readPrimeCode p).eqTrans ((congrMul hlb hev).eqTrans (one_mul _))

/-- The packet's prime test is exactly primality. -/
theorem test_iff_prime {p : PTm k} :
    ((Γ ⊢[PRAAx] le (succ zero) (ap1 primeCode p)) → (Γ ⊢[PRAAx] Primes.prime p)) ∧
      ((Γ ⊢[PRAAx] Primes.prime p) → (Γ ⊢[PRAAx] le (succ zero) (ap1 primeCode p))) :=
  ⟨prime_of_test, fun h => one_le_of_eq_one (test_of_prime h)⟩

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
