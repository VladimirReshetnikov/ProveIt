import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.ChangedLevelPrimeChain
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.EulerProduct
import IPRADerivations.Core.CongruenceTactic

/-!
# First introductions of the primes in the correction mask

The prime-divisor bit in the original correction changes precisely
when the chain multiplies by that prime and the prime did not divide
the preceding level. The finite sum of those changes gives the
difference of the original mask bits at the two endpoint moduli.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelPrimeMask

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.EulerProduct (eB inst2_e)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (isP isP_01 prime_of_isP)
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul (not_dvd_one)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_mul' dvd_self' eq_of_dvd' pos_of_eq_mul)
open ChangedLevelPrimeChain (edge level level_step level_start level_end subst_edge subst_level)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def mask (p A : PTm n) : PTm n := inst2 eB p A

/-- This bit is one only when the edge multiplier is prime (p) and
(p) does not yet divide the preceding level. -/
def firstPrimeBit (p A d : PTm n) : PTm n :=
  isP p*eqb p d*monus one (mask p A)

ipra_subst mask
ipra_subst firstPrimeBit [FactorVector.subst_isP,one,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]

private theorem mask_congr (p : PTm n) {A B : PTm n} (e : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] mask p A ≐ mask p B :=
  congrInst2 eB (.eqRefl p) e

private theorem mask_nonprime {p A : PTm n} (h : Γ ⊢[PRAAx] isP p ≐ zero) :
    Γ ⊢[PRAAx] mask p A ≐ zero := by
  unfold mask
  rw [inst2_e]
  exact mul_eq_zero_of_left h

private theorem mask_on {p A : PTm n} (h : Γ ⊢[PRAAx] isP p ≐ one) (hd : Γ ⊢[PRAAx] dvd p A) :
    Γ ⊢[PRAAx] mask p A ≐ one := by
  unfold mask
  rw [inst2_e]
  exact (congrMul h (eqb_of_eq hd)).eqTrans (one_mul one)

private theorem mask_off {p A : PTm n} (h : Γ ⊢[PRAAx] neg (dvd p A)) :
    Γ ⊢[PRAAx] mask p A ≐ zero := by
  unfold mask
  rw [inst2_e]
  exact mul_eq_zero_of_right (eqb_of_ne h)

private theorem nonmatching_edge {p d : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hd : Γ ⊢[PRAAx] d ≐ one ⋎ prime d) (hne : Γ ⊢[PRAAx] neg (p ≐ d)) :
    Γ ⊢[PRAAx] neg (dvd p d) := by
  refine .orE hd ?_ ?_
  · exact .impI (.impE (not_dvd_one hp.andE₁.wk.wk) (dvd_congr Prf.hyp1 Prf.hyp0))
  · exact .impI (.impE hne.wk.wk (prime_eq_of_dvd Prf.hyp1 hp.andE₁.wk.wk Prf.hyp0))

/-- The exact correction mask grows by the first-introduction bit
when a prime (or the padding value one) multiplies the level. -/
theorem mask_multiply (p A d : PTm n) (hd : Γ ⊢[PRAAx] d ≐ one ⋎ prime d) :
    Γ ⊢[PRAAx] mask p (A*d) ≐ mask p A+firstPrimeBit p A d := by
  refine .orE (isP_01 p) ?_ ?_
  · let Δ := (isP p ≐ zero) :: Γ
    have hz : Δ ⊢[PRAAx] firstPrimeBit p A d ≐ zero :=
      mul_eq_zero_of_left (mul_eq_zero_of_left Prf.hyp0)
    exact (mask_nonprime Prf.hyp0).eqTrans
      (((congrAdd (mask_nonprime Prf.hyp0) hz).eqTrans (zero_add zero)).eqSymm)
  · let Δ := (isP p ≐ one) :: Γ
    have hP : Δ ⊢[PRAAx] isP p ≐ one := Prf.hyp0
    have hp := prime_of_isP hP
    have pp := Common.pos_of_two_le hp.andE₁
    refine .orE (eq_or_ne (rem A p) zero) ?_ ?_
    · let E := dvd p A :: Δ
      have divA : E ⊢[PRAAx] dvd p A := Prf.hyp0
      have a := mask_on hP.wk divA
      have b := mask_on hP.wk (dvd_mul' pp.wk d divA)
      have z : E ⊢[PRAAx] firstPrimeBit p A d ≐ zero :=
        mul_eq_zero_of_right ((congrMonus (.eqRefl one) a).eqTrans (monus_self one))
      exact b.eqTrans (((congrAdd a z).eqTrans (add_zero one)).eqSymm)
    · let E := neg (dvd p A) :: Δ
      have ndA : E ⊢[PRAAx] neg (dvd p A) := Prf.hyp0
      have a := mask_off ndA
      refine .orE (eq_or_ne p d) ?_ ?_
      · let Θ := (p ≐ d) :: E
        have de : Θ ⊢[PRAAx] dvd p d := dvd_congr Prf.hyp0 (dvd_self' pp.wk.wk)
        have mul := dvd_congr (mul_comm d A) (dvd_mul' pp.wk.wk A de)
        have b := mask_on hP.wk.wk mul
        have chosen : Θ ⊢[PRAAx] firstPrimeBit p A d ≐ one :=
          (congrMul (congrMul hP.wk.wk (eqb_of_eq Prf.hyp0))
            ((congrMonus (.eqRefl one) a.wk).eqTrans (monus_zero one))).eqTrans
              (by ipra_ring)
        exact b.eqTrans (((congrAdd a.wk chosen).eqTrans (zero_add one)).eqSymm)
      · let Θ := neg (p ≐ d) :: E
        have z : Θ ⊢[PRAAx] firstPrimeBit p A d ≐ zero :=
          mul_eq_zero_of_left (mul_eq_zero_of_right (eqb_of_ne Prf.hyp0))
        have nd := nonmatching_edge hp.wk.wk hd.wk.wk.wk (Prf.hyp0 : Θ ⊢[PRAAx] neg (p ≐ d))
        have off : Θ ⊢[PRAAx] neg (dvd p (A*d)) := by
          refine .impI (.orE (euclid_lemma_at hp.wk.wk.wk Prf.hyp0) ?_ ?_)
          · exact .impE ndA.wk.wk.wk Prf.hyp0
          · exact .impE nd.wk.wk Prf.hyp0
        exact (mask_off off).eqTrans (((congrAdd a.wk z).eqTrans (zero_add zero)).eqSymm)

theorem mask_edge (p q m i : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] mask p (level q m (succ i)) ≐
      mask p (level q m i)+firstPrimeBit p (level q m i) (edge m i) := by
  have step := level_step q m i hm
  exact (mask_congr p step.andE₂).eqTrans (mask_multiply p (level q m i) (edge m i) step.andE₁)

private def introductionBody : PTm 2 :=
  firstPrimeBit (sndT (sndT (var 1)))
    (level (fstT (var 1)) (fstT (sndT (var 1))) (var 0))
    (edge (fstT (sndT (var 1))) (var 0))

/-- The multiplicity with which a prime is introduced through the
first (i) scheduled edges. -/
def introductions (p q m i : PTm n) : PTm n :=
  ap2 (sumF introductionBody) i (pairT q (pairT m p))

ipra_subst introductions

theorem introduction_at (p q m i : PTm n) :
    Γ ⊢[PRAAx] inst2 introductionBody i (pairT q (pairT m p)) ≐
      firstPrimeBit p (level q m i) (edge m i) := by
  have r := snd_pair (Γ := Γ) q (pairT m p)
  have eQ := fst_pair (Γ := Γ) q (pairT m p)
  have eM := (congrFst r).eqTrans (fst_pair m p)
  have eP := (congrSnd r).eqTrans (snd_pair m p)
  ipra_congr (firstPrimeBit (var 0) (level (var 1) (var 2) (var 3)) (edge (var 2) (var 3)) : PTm 4)
    with [eP,eQ,eM,.eqRefl i] using
      [introductionBody,inst2,subst_firstPrimeBit,subst_level,subst_edge]

theorem introductions_succ (p q m i : PTm n) :
    Γ ⊢[PRAAx] introductions p q m (succ i) ≐
      introductions p q m i+firstPrimeBit p (level q m i) (edge m i) :=
  (sum_succ' introductionBody i (pairT q (pairT m p))).eqTrans
    (congrAdd (.eqRefl _) (introduction_at p q m i))

private def countLaw (p q m i : PTm n) : Fm PTm n :=
  (mask p q+introductions p q m i ≐ mask p (level q m i))

ipra_subst countLaw

theorem mask_count (p q m i : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] mask p q+introductions p q m i ≐ mask p (level q m i) := by
  let sh (x : PTm n) := Syn.shift x
  let P := countLaw (sh p) (sh q) (sh m) (var 0)
  suffices out : Γ ⊢[PRAAx] P.subst (Syn.inst i) by
    simpa only [P,countLaw,sh,Fm.subst_eq,PTm.subst_add,subst_mask,subst_introductions,subst_level,
      Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using out
  refine qfIndUpTo (P := P) i (by simp [P,countLaw,Fm.QF]) ?_ ?_
  · have start : Γ ⊢[PRAAx] countLaw p q m zero :=
      ((congrAdd (.eqRefl _) (sum_zero introductionBody (pairT q (pairT m p)))).eqTrans (add_zero _)).eqTrans
        (mask_congr p (level_start q m hm)).eqSymm
    simpa only [P,sh,subst_countLaw,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using start
  · refine .impI ?_
    let j : PTm (n+1) := var 0
    let Δ := lt j (sh i) :: P :: Γ.map Fm.shift
    let B := firstPrimeBit (sh p) (level (sh q) (sh m) j) (edge (sh m) j)
    let a := mask (sh p) (sh q)
    let I := introductions (sh p) (sh q) (sh m) j
    have hm' : Δ ⊢[PRAAx] le one (sh m) := (Order.shift_one_le hm).wk.wk
    have prev : Δ ⊢[PRAAx] a+I ≐ mask (sh p) (level (sh q) (sh m) j) := Prf.hyp1
    have rearrange : Δ ⊢[PRAAx] a+(I+B) ≐ (a+I)+B := by ipra_ring
    have next : Δ ⊢[PRAAx] countLaw (sh p) (sh q) (sh m) (succ j) :=
      (congrAdd (.eqRefl a) (introductions_succ (sh p) (sh q) (sh m) j)).eqTrans
        (rearrange.eqTrans ((congrAdd prev (.eqRefl B)).eqTrans (mask_edge (sh p) (sh q) (sh m) j hm').eqSymm))
    simpa only [P,Δ,j,sh,subst_countLaw,Syn.subst_var,Syn.repl_zero,subst_repl_shift] using next

/-- The quotient chain introduces each prime exactly as many times as
its correction mask changes between the source and target moduli. -/
theorem introduction_count (p q m : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] introductions p q m m ≐ monus (mask p (q*m)) (mask p q) := by
  have e := (mask_count p q m m hm).eqTrans (mask_congr p (level_end q m hm))
  exact (add_monus' (introductions p q m m) (mask p q)).eqSymm.eqTrans
    (congrMonus e (.eqRefl _))

theorem introduction_count_at_quotient (p q Q : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (hd : Γ ⊢[PRAAx] dvd q Q) :
    let m := quo Q q
    Γ ⊢[PRAAx] introductions p q m m ≐ monus (inst2 eB p Q) (inst2 eB p q) := by
  let m := quo Q q
  have e := eq_of_dvd' hq hd
  have hm := Common.one_le_of_pos (pos_of_eq_mul hQ e)
  exact (introduction_count p q m hm).eqTrans (congrMonus (mask_congr p e.eqSymm) (.eqRefl _))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelPrimeMask
