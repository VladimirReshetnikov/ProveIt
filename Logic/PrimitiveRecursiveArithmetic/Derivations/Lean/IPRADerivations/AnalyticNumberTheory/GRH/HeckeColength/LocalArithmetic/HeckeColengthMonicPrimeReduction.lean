import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthPrimePrecision

/-!
# Monic polynomial division commutes with prime reduction at one step

A long-division step uses the same exponent and coefficient positions
at both precisions. Its subtracting coefficient agrees modulo the
prime because the higher modulus is a multiple of the prime.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMonicPrimeReduction

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_of_balanced_add)
open PacketLanguage
open HeckeColengthPrimePrecision (rem_of_multiple_precision)

set_option autoImplicit false
set_option maxHeartbeats 500000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- Two polynomial words agree at the prime coefficient by coefficient. -/
def primeWordAgreement (q p N A B : PTm k) : Fm PTm k :=
  .all (lt (var 0) (Syn.shift N) ⟶
    rem (coef (Syn.shift q) (Syn.shift A) (var 0)) (Syn.shift p) ≐ coef (Syn.shift p) (Syn.shift B) (var 0))

ipra_subst primeWordAgreement [coef, pw, quo, rem, subst_ap2, Syn.subst_shift, Syn.shift_subst]

private theorem prime_word_agreement_at (q p N A B l : PTm k)
    (h : Γ ⊢[PRAAx] primeWordAgreement q p N A B) (hl : Γ ⊢[PRAAx] lt l N) :
    Γ ⊢[PRAAx] rem (coef q A l) p ≐ coef p B l := by
  have read : Γ ⊢[PRAAx] lt l N ⟶ rem (coef q A l) p ≐ coef p B l := by
    ipra_simpa_inst [primeWordAgreement, coef, rem, quo, pw, Fm.subst_imp, Fm.subst_eq, subst_lt, subst_ap2] using
      Prf.allE l h
  exact read.impE hl

private theorem monic_at_congr_index (q d F : PTm k) {i j : PTm k} (h : Γ ⊢[PRAAx] i ≐ j) :
    Γ ⊢[PRAAx] app PacketPolynomial.monicAt (four q d F i) ≐ app PacketPolynomial.monicAt (four q d F j) := by
  refine congrApp PacketPolynomial.monicAt (fun l ↦ ?_)
  rcases casesFour l with rfl | rfl | rfl | rfl
  · exact .eqRefl _
  · exact .eqRefl _
  · exact .eqRefl _
  · exact h

private theorem monic_at_prime_agreement (q p d Aq Ap l : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] le one p)
    (h : Γ ⊢[PRAAx] primeWordAgreement q p d Aq Ap) :
    Γ ⊢[PRAAx] rem (app PacketPolynomial.monicAt (four q d Aq l)) p ≐
      rem (app PacketPolynomial.monicAt (four p d Ap l)) p := by
  refine .orE (lt_or_le l d) ?_ ?_
  · let Δ := lt l d :: Γ
    have hl : Δ ⊢[PRAAx] lt l d := Prf.hyp0
    have lhs := (monic_low (p := q) (w := Aq) hl).eqTrans (digit_lib q Aq l hq.wk)
    have rhs := (monic_low (p := p) (w := Ap) hl).eqTrans (digit_lib p Ap l hp.wk)
    exact (congrAp2 remF lhs (.eqRefl p)).eqTrans
      (rem_eq_of_eq_rem (Common.pos_of_one_le hp.wk) (prime_word_agreement_at q p d Aq Ap l h.wk hl).eqSymm |>.eqSymm |>.eqTrans
        (congrAp2 remF rhs.eqSymm (.eqRefl p)))
  · let Δ := le d l :: Γ
    have hl : Δ ⊢[PRAAx] le d l := Prf.hyp0
    refine .orE (lt_or_eq_of_le hl) ?_ ?_
    · let Ξ := lt d l :: Δ
      have high : Ξ ⊢[PRAAx] lt d l := Prf.hyp0
      exact congrAp2 remF ((monic_high (p := q) (w := Aq) high).eqTrans
        (monic_high (p := p) (w := Ap) high).eqSymm) (.eqRefl p)
    · let Ξ := (d ≐ l) :: Δ
      have top : Ξ ⊢[PRAAx] d ≐ l := Prf.hyp0
      have lhs := (monic_at_congr_index q d Aq top.eqSymm).eqTrans (monic_top q d Aq)
      have rhs := (monic_at_congr_index p d Ap top.eqSymm).eqTrans (monic_top p d Ap)
      exact congrAp2 remF (lhs.eqTrans rhs.eqSymm) (.eqRefl p)

private theorem subtracting_coefficient_agrees (q p m x y : PTm k)
    (hp : Γ ⊢[PRAAx] le one p) (multiple : Γ ⊢[PRAAx] q ≐ p*m)
    (hx : Γ ⊢[PRAAx] le x q) (hy : Γ ⊢[PRAAx] le y p)
    (h : Γ ⊢[PRAAx] rem x p ≐ rem y p) :
    Γ ⊢[PRAAx] rem (monus q x) p ≐ rem (monus p y) p := by
  have positive := Common.pos_of_one_le hp
  have large := (congrAp2 remF (multiple.eqTrans (zero_add (p*m)).eqSymm) (.eqRefl p)).eqTrans
    ((rem_add_mul' positive).eqTrans (rem_zero p))
  have small := (congrAp2 remF (by ipra_ring : Γ ⊢[PRAAx] p ≐ zero+p*one) (.eqRefl p)).eqTrans
    ((rem_add_mul' positive).eqTrans (rem_zero p))
  exact rem_of_balanced_add positive ((add_comm _ _).eqTrans (eq_add_of_le hx).eqSymm)
    ((add_comm _ _).eqTrans (eq_add_of_le hy).eqSymm) h (large.eqTrans small.eqSymm)

/-- If input words, monic relations, and cleared coefficients agree
at the prime, one actual long-division step keeps this agreement. -/
theorem monic_prime_step_at (q p m N d Fq Fp Rq Rp s cq cp l : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] le one p) (multiple : Γ ⊢[PRAAx] q ≐ p*m)
    (hl : Γ ⊢[PRAAx] lt l N) (hcq : Γ ⊢[PRAAx] le cq q) (hcp : Γ ⊢[PRAAx] le cp p)
    (rel : Γ ⊢[PRAAx] primeWordAgreement q p d Fq Fp)
    (word : Γ ⊢[PRAAx] primeWordAgreement q p N Rq Rp)
    (clear : Γ ⊢[PRAAx] rem cq p ≐ rem cp p) :
    Γ ⊢[PRAAx] rem (coef q (stepTm q N d Fq Rq s cq) l) p ≐ coef p (stepTm p N d Fp Rp s cp) l := by
  let f := app PacketPolynomial.monicAt (four q d Fq (monus l s))
  let g := app PacketPolynomial.monicAt (four p d Fp (monus l s))
  let x := coef q Rq l + monus q cq * leBit s l * f
  let y := coef p Rp l + monus p cp * leBit s l * g
  have pos := Common.pos_of_one_le hp
  have w := rem_eq_of_eq_rem pos (prime_word_agreement_at q p N Rq Rp l word hl).eqSymm
  have c := subtracting_coefficient_agrees q p m cq cp hp multiple hcq hcp clear
  have monic := monic_at_prime_agreement q p d Fq Fp (monus l s) hq hp rel
  have same : Γ ⊢[PRAAx] rem x p ≐ rem y p :=
    rem_add_congr pos w.eqSymm (rem_mul_congr pos (rem_mul_congr pos c (.eqRefl _)) monic)
  have left : Γ ⊢[PRAAx] coef q (stepTm q N d Fq Rq s cq) l ≐ rem x q :=
    (step_coef q N d Fq Rq s cq hq hl).eqTrans (stepVal_lib q d Fq Rq s cq l hq)
  have right : Γ ⊢[PRAAx] coef p (stepTm p N d Fp Rp s cp) l ≐ rem y p :=
    (step_coef p N d Fp Rp s cp hp hl).eqTrans (stepVal_lib p d Fp Rp s cp l hp)
  exact (congrAp2 remF left (.eqRefl p)).eqTrans
    ((rem_of_multiple_precision q p m x hq hp multiple).eqTrans (same.eqTrans right.eqSymm))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMonicPrimeReduction
