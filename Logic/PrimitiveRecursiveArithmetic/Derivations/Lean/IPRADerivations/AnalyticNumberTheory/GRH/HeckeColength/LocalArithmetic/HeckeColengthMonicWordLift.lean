import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthIrreducibleSearch
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicTensor

/-!
# Lift the computed lower coefficients to the chosen precision

Each base-`p` digit is used as its least nonnegative integer lift.
Repack those integers in base `p^h`; the leading coefficient remains
implicit in the original monic tensor computation.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMonicWordLift

open_ipra exports
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (code cB ev_curry code_lt rem_of_lt)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord subst_firstMonicIrreducibleWord)
open HeckeColengthMonicTensor (selectedRawDeterminantFromMonic subst_selectedRawDeterminantFromMonic)

set_option autoImplicit false
set_option maxHeartbeats 310000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def liftBody : PTm 2 := digit (fstT (var 1)) (sndT (var 1)) (var 0)

private theorem lift_body_at (p W i : PTm k) :
    Γ ⊢[PRAAx] inst2 liftBody i (pairT p W) ≐ digit p W i := by
  simp only [liftBody, inst2, subst_digit, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (digit (var 0) (var 1) (var 2) : PTm 3) with [fst_pair p W, snd_pair p W, .eqRefl i]

/-- Repack the first `d` digits from base `p` in the larger base. -/
def liftMonicWord (p q d W : PTm k) : PTm k := code liftBody d q (pairT p W)

ipra_subst liftMonicWord [code, subst_ap2, subst_pairT]

theorem lift_monic_word_lt (p q d W : PTm k) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] lt (liftMonicWord p q d W) (pw q d) :=
  code_lt liftBody (Common.pos_of_one_le hq) _ _

/-- A live coefficient of the lifted word is exactly the original
natural digit, without choosing arbitrary lifts. -/
theorem lift_monic_word_digit_at (p q d W i : PTm k) (hp : Γ ⊢[PRAAx] le one p)
    (hpq : Γ ⊢[PRAAx] le p q) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] digit q (liftMonicWord p q d W) i ≐ digit p W i := by
  have hq := Common.pos_of_one_le (le_trans hp hpq)
  have bound : Γ ⊢[PRAAx] lt (digit p W i) q :=
    lt_of_lt_of_le (LeanProofs.IPRA.AnalyticNumberTheory.GRH.rem_lt (quo W (pw p i)) p hp) hpq
  exact (ev_curry liftBody hq hi (pairT p W)).eqTrans
    ((congrAp2 remF (lift_body_at p W i) (.eqRefl q)).eqTrans (rem_of_lt hq bound))

/-- The prescribed monic word at modulus `p^h` is the integer lift
of the least accepted degree-`d` word modulo `p`. -/
def prescribedMonicWord (p h d : PTm k) : PTm k :=
  liftMonicWord p (pw p h) d (firstMonicIrreducibleWord p d)

ipra_subst prescribedMonicWord [subst_liftMonicWord, subst_firstMonicIrreducibleWord]

/-- With positive precision, the prescribed monic relation has the
exact coefficient digits of the selected prime-field polynomial. -/
theorem prescribed_monic_word_digit_at (p h d i : PTm k)
    (hp : Γ ⊢[PRAAx] le one p) (hh : Γ ⊢[PRAAx] le one h) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] digit (pw p h) (prescribedMonicWord p h d) i ≐
      digit p (firstMonicIrreducibleWord p d) i :=
  lift_monic_word_digit_at p (pw p h) d (firstMonicIrreducibleWord p d) i hp
    (le_congr (pw_one p) (.eqRefl _) (pw_le_pw_exp hp hh)) hi

/-- The source determinant computation with prescribed monic relation
and multiplication tensor at the same prime-power precision. -/
def selectedRawDeterminantFromPrime (p h d S v W : PTm k) : PTm k :=
  selectedRawDeterminantFromMonic (pw p h) d (prescribedMonicWord p h d) S v W

ipra_subst selectedRawDeterminantFromPrime
  [subst_selectedRawDeterminantFromMonic, subst_prescribedMonicWord]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMonicWordLift
