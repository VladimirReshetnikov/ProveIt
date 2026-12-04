import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicPrimeDivision
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicWordLift

/-!
# The prescribed monic tensor reduces to the prime tensor

The coefficient word is the actual lift of the monic relation from
the residue prime. Each reduced power therefore has the same live
coefficients after reducing the lifted tensor back at the prime.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMonicTensorPrime

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (pw_lt_exp)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)
open LeanProofs.IPRA.Foundations.SequenceComposition (add_lt_left)
open HeckeColengthMonicPrimeDivision (monic_prime_division_agreement)
open HeckeColengthMonicPrimeReduction (primeWordAgreement)
open HeckeColengthMonicTensor (monicPowerWord monicProductWord monic_product_word_digit_at)
open HeckeColengthMonicUnitReading (power_digit)
open HeckeColengthMonicWordLift (liftMonicWord subst_liftMonicWord lift_monic_word_digit_at)

set_option autoImplicit false
set_option maxHeartbeats 460000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private theorem digit_already_reduced (p W l : PTm k) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] rem (digit p W l) p ≐ digit p W l :=
  rem_rem' (quo W (pw p l)) (Common.pos_of_one_le hp)

private theorem monic_lift_agrees (q p d W : PTm k)
    (hp : Γ ⊢[PRAAx] le one p) (hpq : Γ ⊢[PRAAx] le p q) :
    Γ ⊢[PRAAx] primeWordAgreement q p d (liftMonicWord p q d W) W := by
  refine .allI (.impI ?_)
  let q' := Syn.shift q
  let p' := Syn.shift p
  let d' := Syn.shift d
  let W' := Syn.shift W
  let l : PTm (k+1) := var 0
  let Δ := lt l d' :: Γ.map Fm.shift
  have live : Δ ⊢[PRAAx] lt l d' := Prf.hyp0
  have pos : Δ ⊢[PRAAx] le one p' := (Order.shift_one_le hp).wk
  have coefLift := lift_monic_word_digit_at p' q' d' W' l pos (Order.shift_le hpq).wk live
  simpa only [Δ, q', p', d', W', l, Syn.shift, subst_liftMonicWord, digit, Probability.ProductPower.dg, coef, rem, quo, pw] using
    (congrAp2 remF coefLift (.eqRefl p')).eqTrans (digit_already_reduced p' W' l pos)

private theorem power_word_agrees (q p N j : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] primeWordAgreement q p N (pw q j) (pw p j) := by
  refine .allI (.impI ?_)
  let q' := Syn.shift q
  let p' := Syn.shift p
  let j' := Syn.shift j
  let l : PTm (k+1) := var 0
  let Δ := lt l (Syn.shift N) :: Γ.map Fm.shift
  have equal : Δ ⊢[PRAAx] digit q' (pw q' j') l ≐ digit p' (pw p' j') l :=
    (power_digit q' j' l (shift_two_le hq).wk).eqTrans (power_digit p' j' l (shift_two_le hp).wk).eqSymm
  have reduced := digit_already_reduced p' (pw p' j') l ((Order.shift_one_le (le_trans le_one_two hp)).wk : Δ ⊢[PRAAx] le one p')
  simpa only [Δ, q', p', j', l, Syn.shift, digit, Probability.ProductPower.dg, coef, rem, quo, pw, subst_ap2] using (congrAp2 remF equal (.eqRefl p')).eqTrans reduced

/-- The actual two basis-product words coincide in every live
coefficient when the lifted word is reduced at the prime. -/
theorem monic_power_word_prime_at (q p m d W i j l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) (hpq : Γ ⊢[PRAAx] le p q)
    (multiple : Γ ⊢[PRAAx] q ≐ p*m)
    (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) (hl : Γ ⊢[PRAAx] lt l d) :
    Γ ⊢[PRAAx] rem (digit q (monicPowerWord q d (liftMonicWord p q d W) i j) l) p ≐
      digit p (monicPowerWord p d W i j) l := by
  let Fq := liftMonicWord p q d W
  have first := lt_congr (add_comm j i) (add_comm j d) (add_lt_left j hi)
  have exponent : Γ ⊢[PRAAx] lt (i+j) (d+d) :=
    lt_of_lt_of_le first (le_of_lt (add_lt_left d hj))
  have agreement := monic_prime_division_agreement q p m d d Fq W (pw q (i+j)) (pw p (i+j))
    (le_trans le_one_two hq) (le_trans le_one_two hp) multiple (monic_lift_agrees q p d W (le_trans le_one_two hp) hpq)
    (power_word_agrees q p (d+d) (i+j) hq hp) (pw_lt_exp hp exponent)
  have atDigit : Γ ⊢[PRAAx] lt l (d+d) ⟶ rem (digit q (monicPowerWord q d Fq i j) l) p ≐
      digit p (monicPowerWord p d W i j) l := by
    ipra_simpa_inst [primeWordAgreement, digit, Probability.ProductPower.dg, coef, rem, quo, pw, Fm.subst_imp, Fm.subst_eq, subst_lt, subst_ap2,
      subst_remAt, PTm.subst_add, monicPowerWord] using Prf.allE l agreement
  exact atDigit.impE (lt_of_lt_of_le hl (le_add_right d d))

/-- This is the same packed tensor digit used by the original
product program, at the original power-basis address. -/
theorem monic_product_word_prime_at (q p m d W i j l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) (hpq : Γ ⊢[PRAAx] le p q)
    (multiple : Γ ⊢[PRAAx] q ≐ p*m) (hd : Γ ⊢[PRAAx] le one d)
    (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) (hl : Γ ⊢[PRAAx] lt l d) :
    let address := l+d*(j+d*i)
    Γ ⊢[PRAAx] rem (digit q (monicProductWord q d (liftMonicWord p q d W)) address) p ≐
      digit p (monicProductWord p d W) address := by
  let Fq := liftMonicWord p q d W
  have qRead := monic_product_word_digit_at q d Fq i j l (le_trans le_one_two hq) hd hi hj hl
  have pRead := monic_product_word_digit_at p d W i j l (le_trans le_one_two hp) hd hi hj hl
  exact (congrAp2 remF qRead (.eqRefl p)).eqTrans
    ((monic_power_word_prime_at q p m d W i j l hq hp hpq multiple hi hj hl).eqTrans pRead.eqSymm)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMonicTensorPrime
