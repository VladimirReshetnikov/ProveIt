import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorCenterHead
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalMultiples
import IPRADerivations.Analysis.Polynomials.RootFinding.DominantTerms.DirectionSelection.GaussianDominantPairAlgebra

/-! Reindex the exact coprime harmonic head on an aligned prefix of
positive multiples of a number coprime to the source modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorCenterMultiples

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime
  (coprime_dvd_left coprime_mul dvd_of_eq' gcd_comm_one eq_one_of_coprime_dvd)
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (cop_left cop_right)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianRationalHorner (qmul qadd qzero ofGaussian_canonical canonical_congr)
open GaussianRationalSyntheticDivision (qzero_add qzero_canonical qmul_congr qadd_congr qmul_zero_left)
open GaussianReciprocalHorner (qadd_zero_right)
open GaussianDominantPairAlgebra (radiusPoint radius_congr radius_multiply subst_radiusPoint)
open GaussianRationalFiniteSum (sum multiplyBody multiply_body_at sum_multiply add_shuffle)
open GaussianRationalMultiples (multipleBody multipleBit bit_at strideBody stride_at successor_stride sum_multiples)
open GaussianRationalBlockSums (mask_zero mask_kept)
open PrincipalTaylorCenterHead (headTerm headBody head head_body_at subst_headTerm)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The source unit bit is unchanged when multiplying its argument
by a positive number coprime to its modulus. -/
theorem unit_bit_multiple (q p m : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hp : Γ ⊢[PRAAx] p ≐ succ (pred p))
    (hm : Γ ⊢[PRAAx] m ≐ succ (pred m)) (hcop : Γ ⊢[PRAAx] gcd p q ≐ one) :
    Γ ⊢[PRAAx] eqb (gcd (p*m) q) one ≐ eqb (gcd m q) one := by
  have hmDvd : Γ ⊢[PRAAx] dvd m (p*m) := dvd_of_eq' hm (mul_comm p m)
  have hpm : Γ ⊢[PRAAx] p*m ≐ succ (pred (p*m)) :=
    Common.pos_of_one_le (Common.one_le_mul _ _ (Common.one_le_of_pos hp) (Common.one_le_of_pos hm))
  refine .orE (Common.eqb_zero_or_one (gcd m q) one) ?_ ?_
  · have e : (eqb (gcd m q) one ≐ zero) :: Γ ⊢[PRAAx] eqb (gcd m q) one ≐ zero := Prf.hyp0
    have no : (eqb (gcd m q) one ≐ zero) :: Γ ⊢[PRAAx] neg (gcd (p*m) q ≐ one) :=
      .impI (succ_ne_zero' _ ((eqb_of_eq (coprime_dvd_left hm.wk.wk hmDvd.wk.wk Prf.hyp0)).eqSymm.eqTrans e.wk))
    exact (eqb_of_ne no).eqTrans e.eqSymm
  · have e : (eqb (gcd m q) one ≐ one) :: Γ ⊢[PRAAx] eqb (gcd m q) one ≐ one := Prf.hyp0
    have cop := coprime_mul hq.wk (gcd_comm_one hq.wk hcop.wk)
      (gcd_comm_one hq.wk (Common.eq_of_eqb e))
    exact (eqb_of_eq (gcd_comm_one hpm.wk cop)).eqTrans e.eqSymm

def reciprocalPower (p a : PTm n) : PTm n := radiusPoint one (pw p a)

ipra_subst reciprocalPower

theorem term_at_multiple (q p a m : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hp : Γ ⊢[PRAAx] p ≐ succ (pred p))
    (hm : Γ ⊢[PRAAx] m ≐ succ (pred m)) (hcop : Γ ⊢[PRAAx] gcd p q ≐ one) :
    Γ ⊢[PRAAx] headTerm q a (p*m) ≐ qmul (reciprocalPower p a) (headTerm q a m) := by
  let M := eqb (gcd m q) one
  let B := pw p a
  let D := pw m a
  have hB := pw_one_le (Common.one_le_of_pos hp) a
  have hD := pw_one_le (Common.one_le_of_pos hm) a
  have e : Γ ⊢[PRAAx] headTerm q a (p*m) ≐ radiusPoint M (B*D) :=
    radius_congr (unit_bit_multiple q p m hq hp hm hcop) (pw_mul_bases p m a)
  exact e.eqTrans ((radius_congr (one_mul M).eqSymm (.eqRefl _)).eqTrans (radius_multiply one B M D hB hD).eqSymm)

private theorem stride_row (q p a i : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hp : Γ ⊢[PRAAx] p ≐ succ (pred p))
    (hcop : Γ ⊢[PRAAx] gcd p q ≐ one) :
    Γ ⊢[PRAAx] inst2 (strideBody headBody) i (pairT p (pairT q a)) ≐
      inst2 (multiplyBody headBody) i (pairT (reciprocalPower p a) (pairT q a)) := by
  let m := succ i
  have hterm : Γ ⊢[PRAAx] headTerm q a (succ (pred (p*m))) ≐ headTerm q a (p*m) := by
    ipra_congr (headTerm (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl q,.eqRefl a,successor_stride p i hp]
  have value := (head_body_at q a (pred (p*m))).eqTrans
    (hterm.eqTrans (term_at_multiple q p a m hq hp (Common.pos_of_one_le (Common.one_le_succ i)) hcop))
  exact (stride_at headBody p i (pairT q a)).eqTrans
    ((GaussianRationalSyntheticDivision.qadd_congr (.eqRefl _) value).eqTrans
      ((qzero_add _ (GaussianRationalHorner.qmul_canonical _ _)).eqTrans
        ((qmul_congr (.eqRefl _) (head_body_at q a i).eqSymm).eqTrans
          (multiply_body_at headBody (reciprocalPower p a) i (pairT q a)).eqSymm)))

/-- Summing the actual finite head only at positive multiples of a
coprime stride multiplies the shorter head by the exact reciprocal power. -/
theorem aligned_head_multiples (q p a L : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hp : Γ ⊢[PRAAx] p ≐ succ (pred p))
    (hcop : Γ ⊢[PRAAx] gcd p q ≐ one) :
    Γ ⊢[PRAAx] sum (multipleBody headBody) (p*L) (pairT p (pairT q a)) ≐
      qmul (reciprocalPower p a) (head L q a) := by
  refine (sum_multiples headBody p L (pairT q a) hp).eqTrans ?_
  refine (GaussianRationalFiniteSum.sum_congr_bounded (strideBody headBody) (multiplyBody headBody) L
    (pairT p (pairT q a)) (pairT (reciprocalPower p a) (pairT q a)) (.allI (.impI ?_))).eqTrans
    (sum_multiply headBody (reciprocalPower p a) L (pairT q a))
  let sh (t : PTm n) := Syn.shift t
  have hqs : Γ.map Fm.shift ⊢[PRAAx] sh q ≐ succ (pred (sh q)) := by
    simpa only [sh,Fm.shift,Fm.subst_eq,Syn.shift,PTm.subst_pred,ConciseIPRA.PTm.subst_succ] using hq.shift
  have hps : Γ.map Fm.shift ⊢[PRAAx] sh p ≐ succ (pred (sh p)) := by
    simpa only [sh,Fm.shift,Fm.subst_eq,Syn.shift,PTm.subst_pred,ConciseIPRA.PTm.subst_succ] using hp.shift
  have hcs : Γ.map Fm.shift ⊢[PRAAx] gcd (sh p) (sh q) ≐ one := Gcd.shift_coprime hcop
  simpa only [sh,Syn.shift,subst_pairT,subst_reciprocalPower] using
    stride_row (sh q) (sh p) (sh a) (var 0) hqs.wk hps.wk hcs.wk

private theorem nonunit_term (q a m : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] neg (gcd m q ≐ one)) :
    Γ ⊢[PRAAx] headTerm q a m ≐ qzero := by
  let D := pw m a
  have e : Γ ⊢[PRAAx] qmul qzero (radiusPoint one D) ≐ radiusPoint zero D :=
    (radius_multiply zero one one D (le_refl _) (pw_one_le hm a)).eqTrans
      (radius_congr (zero_mul _) (one_mul _))
  exact (radius_congr (eqb_of_ne h) (.eqRefl D)).eqTrans (e.eqSymm.eqTrans (qmul_zero_left _))

private theorem principal_row_split (q p a i : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] inst2 headBody i (pairT q a) ≐
      qadd (inst2 headBody i (pairT (q*p) a))
        (inst2 (multipleBody headBody) i (pairT p (pairT q a))) := by
  let m := succ i
  have he := head_body_at (Γ := Γ) q a i
  have he' := head_body_at (Γ := Γ) (q*p) a i
  have hm : Γ ⊢[PRAAx] le one m := Common.one_le_succ i
  have hmp : Γ ⊢[PRAAx] m ≐ succ (pred m) := Common.pos_of_one_le hm
  have hcanon := canonical_congr he (ofGaussian_canonical _ _ (pw_one_le hm a))
  have primePositive := prime_eq_succ_pred hp
  refine .orE (eq_or_ne (rem m p) zero) ?_ ?_
  · let Δ := (rem m p ≐ zero) :: Γ
    have hn : Δ ⊢[PRAAx] dvd p m := Prf.hyp0
    have e : Δ ⊢[PRAAx] inst2 multipleBit i p ≐ one := by rw [bit_at]; exact eqb_of_eq hn
    have on : Δ ⊢[PRAAx] neg (inst2 multipleBit i p ≐ zero) :=
      .impI (succ_ne_zero' _ (e.wk.eqSymm.eqTrans Prf.hyp0))
    have off : Δ ⊢[PRAAx] neg (gcd m (q*p) ≐ one) := by
      refine .impI ?_
      have cop : (gcd m (q*p) ≐ one) :: Δ ⊢[PRAAx] gcd m p ≐ one :=
        cop_right primePositive.wk.wk Prf.hyp0
      have oneP := eq_one_of_coprime_dvd primePositive.wk.wk
        (gcd_comm_one primePositive.wk.wk cop) hn.wk
      exact lt_irrefl one _ (lt_congr (.eqRefl _) oneP hp.andE₁.wk.wk)
    exact ((qadd_congr (he'.wk.eqTrans (nonunit_term (q*p) a m hm.wk off))
      (mask_kept multipleBit headBody p (pairT q a) i on)).eqTrans (qzero_add _ hcanon.wk)).eqSymm
  · let Δ := neg (rem m p ≐ zero) :: Γ
    have hn : Δ ⊢[PRAAx] neg (dvd p m) := Prf.hyp0
    have off : Δ ⊢[PRAAx] inst2 multipleBit i p ≐ zero := by rw [bit_at]; exact eqb_of_ne hn
    have cop : Δ ⊢[PRAAx] gcd m p ≐ one := gcd_comm_one hmp.wk (gcd_prime hp.wk hn)
    have eqMask : Δ ⊢[PRAAx] eqb (gcd m (q*p)) one ≐ eqb (gcd m q) one := by
      refine .orE (eq_or_ne (gcd m q) one) ?_ ?_
      · exact (eqb_of_eq (coprime_mul hmp.wk.wk Prf.hyp0 cop.wk)).eqTrans (eqb_of_eq Prf.hyp0).eqSymm
      · have nd : neg (gcd m q ≐ one) :: Δ ⊢[PRAAx] neg (gcd m (q*p) ≐ one) :=
          .impI (.impE Prf.hyp1 (cop_left hq.wk.wk.wk Prf.hyp0))
        exact (eqb_of_ne nd).eqTrans (eqb_of_ne Prf.hyp0).eqSymm
    have same : Δ ⊢[PRAAx] headTerm (q*p) a m ≐ headTerm q a m := radius_congr eqMask (.eqRefl _)
    exact ((qadd_congr (he'.wk.eqTrans (same.eqTrans he.wk.eqSymm))
      (mask_zero multipleBit headBody p (pairT q a) i off)).eqTrans (qadd_zero_right _ hcanon.wk)).eqSymm

private def partition (q p a L : PTm n) : Fm PTm n := head L q a ≐
  qadd (head L (q*p) a) (sum (multipleBody headBody) L (pairT p (pairT q a)))

ipra_subst partition

private theorem partition_step (q p a L : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hp : Γ ⊢[PRAAx] prime p)
    (ih : Γ ⊢[PRAAx] partition q p a L) : Γ ⊢[PRAAx] partition q p a (succ L) := by
  have row := principal_row_split q p a L hq hp
  exact (GaussianRationalFiniteSum.sum_succ headBody L (pairT q a)).eqTrans
    ((qadd_congr ih row).eqTrans ((add_shuffle _ _ _ _).eqTrans
      (qadd_congr (GaussianRationalFiniteSum.sum_succ headBody L (pairT (q*p) a)).eqSymm
        (GaussianRationalFiniteSum.sum_succ (multipleBody headBody) L (pairT p (pairT q a))).eqSymm)))

private theorem head_partition (q p a L : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] partition q p a L := by
  let sh (t : PTm n) := Syn.shift t
  have hqs : Γ.map Fm.shift ⊢[PRAAx] sh q ≐ succ (pred (sh q)) := by
    simpa only [sh,Fm.shift,Fm.subst_eq,Syn.shift,PTm.subst_pred,ConciseIPRA.PTm.subst_succ] using hq.shift
  have hps : Γ.map Fm.shift ⊢[PRAAx] prime (sh p) := by simpa [sh,Fm.shift,Syn.shift] using hp.shift
  have all : Γ ⊢[PRAAx] Fm.all (partition (sh q) (sh p) (sh a) (var 0)) := by
    ipra_qfind [sh,subst_partition]
    · exact (GaussianRationalFiniteSum.sum_zero headBody (pairT q a)).eqTrans ((qzero_add _ qzero_canonical).eqSymm.eqTrans
        (qadd_congr (GaussianRationalFiniteSum.sum_zero headBody (pairT (q*p) a)).eqSymm
          (GaussianRationalFiniteSum.sum_zero (multipleBody headBody) (pairT p (pairT q a))).eqSymm))
    · exact partition_step _ _ _ _ hqs.wk hps.wk Prf.hyp0
  ipra_simpa_inst [sh,subst_partition] using all.allE L

/-- A new prime deletes exactly the aligned positive-multiple head.
The removed head is weighted by the exact reciprocal power of the
prime, with no phase or coefficient clock assumption. -/
theorem aligned_prime_head (q p a L : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hp : Γ ⊢[PRAAx] prime p)
    (hnew : Γ ⊢[PRAAx] neg (dvd p q)) :
    Γ ⊢[PRAAx] head (p*L) q a ≐
      qadd (head (p*L) (q*p) a) (qmul (reciprocalPower p a) (head L q a)) :=
  (head_partition q p a (p*L) hq hp).eqTrans
    (qadd_congr (.eqRefl _) (aligned_head_multiples q p a L hq (prime_eq_succ_pred hp) (gcd_prime hp hnew)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorCenterMultiples
