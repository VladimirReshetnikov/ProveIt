import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.ChangedLevelPrimeChain

/-!
# Divisibility at each intermediate level

The unprocessed trace divides the quotient. Cancelling it from the
two exact factor decompositions gives an explicit multiple of the
source modulus at every stage.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelPrimeChainBounds

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.FactorTrace (trT)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime
  (dvd_of_eq' dvd_le' eq_of_dvd' pos_of_eq_mul)
open ChangedLevelPrimeChain (level edge trace_positive trace_divides level_decomposition
  level_positive level_divides_target level_step)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The literal multiplier of the source modulus is the processed
part of the quotient. -/
theorem level_source_factor (q m i : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] level q m i ≐ q*quo m (trT i m) := by
  let r := trT i m
  let w := quo m r
  have hr := Common.pos_of_one_le (trace_positive m i hm)
  have e : Γ ⊢[PRAAx] m ≐ r*w := eq_of_dvd' hr (trace_divides m i hm)
  have same : Γ ⊢[PRAAx] r*level q m i ≐ r*(q*w) :=
    (level_decomposition q m i hm).eqSymm.eqTrans
      ((congrMul (.eqRefl q) e).eqTrans (by ipra_ring))
  exact Common.mul_cancel_eq hr same

theorem source_divides_level (q m i : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] dvd q (level q m i) :=
  dvd_of_eq' (Common.pos_of_one_le hq) (level_source_factor q m i hm)

/-- The adjacent level extends the current level, including after the
trace has reached one. -/
theorem level_divides_next (q m i : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] dvd (level q m i) (level q m (succ i)) :=
  dvd_of_eq' (Common.pos_of_one_le (level_positive q m i hq hm)) (level_step q m i hm).andE₂

theorem source_le_level (q m i : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] le q (level q m i) :=
  dvd_le' (Common.pos_of_one_le hq) (source_divides_level q m i hq hm)
    (Common.pos_of_one_le (level_positive q m i hq hm))

theorem level_le_target (q m i : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] le (level q m i) (q*m) :=
  dvd_le' (Common.pos_of_one_le (level_positive q m i hq hm)) (level_divides_target q m i hq hm)
    (Common.pos_of_one_le (Common.one_le_mul q m hq hm))

/-- The literal quotient gives the positive intermediate modulus and
its divisibility and order relations to the original endpoints. -/
theorem quotient_level_bounds (q Q i : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (hdiv : Γ ⊢[PRAAx] dvd q Q) :
    let L := level q (quo Q q) i
    Γ ⊢[PRAAx] (L ≐ succ (pred L)) ⋏ (dvd q L ⋏ dvd L Q) ⋏ (le q L ⋏ le L Q) := by
  let m := quo Q q
  have e := eq_of_dvd' hq hdiv
  have hm := Common.one_le_of_pos (pos_of_eq_mul hQ e)
  have hq' := Common.one_le_of_pos hq
  exact .andI (Common.pos_of_one_le (level_positive q m i hq' hm))
    (.andI (.andI (source_divides_level q m i hq' hm) (dvd_congr e.eqSymm (level_divides_target q m i hq' hm)))
      (.andI (source_le_level q m i hq' hm) (le_congr (.eqRefl _) e.eqSymm (level_le_target q m i hq' hm))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelPrimeChainBounds
