import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.ChangedLevelPrimeFactor

/-!
# Raising the exponent of a prime already in the modulus

At a prime dividing the source level, all positive multiples already
have zero sampled character value. The local term and the whole removed
stride prefix therefore vanish exactly at all clocks.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelRepeatedPrime

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime
  (dvd_of_eq' dvd_self' coprime_dvd_left eq_one_of_coprime_dvd gcd_comm_one)
open GaussianRationalHorner (qzero qadd canonical)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left qadd_congr qzero_add qzero_canonical)
open GaussianReciprocalHorner (qadd_zero_right)
open GaussianRationalMultiples (strideBody stride_at successor_stride)
open GaussianRationalMatrixFiniteSums (sum_zero_of_terms zeroTerms)
open CorrectedCharacterWeightedTail (body)
open ChangedLevelExponentPacket (changedIndex)
open ChangedLevelPrimePrefix
  (prefixData subst_prefixData removedPrefix source_row source_sample_zero aligned_prefix_partition)
open ChangedLevelPrimeFactor (primeSample subst_primeSample)
open GeneratedExponentTables (count)
open RawCharacterPrunedSampling (shortPrefix)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem nonunit_common_prime (q d N : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hp : Γ ⊢[PRAAx] prime d)
    (hdiv : Γ ⊢[PRAAx] dvd d q) (hN : Γ ⊢[PRAAx] dvd d N) :
    Γ ⊢[PRAAx] neg (gcd N q ≐ one) := by
  refine .impI ?_
  let Δ := (gcd N q ≐ one) :: Γ
  have hd : Δ ⊢[PRAAx] d ≐ succ (pred d) := prime_eq_succ_pred hp.wk
  have hback : Δ ⊢[PRAAx] gcd q N ≐ one := gcd_comm_one hq.wk Prf.hyp0
  have same := eq_one_of_coprime_dvd hd (coprime_dvd_left hd hdiv.wk hback) hN.wk
  exact lt_irrefl one _ (lt_congr (.eqRefl _) same hp.andE₁.wk)

private theorem zero_at_multiple (q ordinal c K p d a b tpos tneg den N : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hi : Γ ⊢[PRAAx] lt ordinal (count q))
    (hp : Γ ⊢[PRAAx] prime d) (hdiv : Γ ⊢[PRAAx] dvd d q) (hN : Γ ⊢[PRAAx] dvd d N) :
    Γ ⊢[PRAAx] primeSample q ordinal c K p N a b tpos tneg den ≐ qzero := by
  have root := source_sample_zero q ordinal c N hq hi (nonunit_common_prime q d N hq hp hdiv hN)
  exact (qmul_congr root (.eqRefl _)).eqTrans (qmul_zero_left _)

/-- The actual local Euler term vanishes at a prime already in the
source modulus, independently of all observation clocks. -/
theorem dividing_prime_sample_zero (q ordinal c K p d a b tpos tneg den : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hi : Γ ⊢[PRAAx] lt ordinal (count q))
    (hp : Γ ⊢[PRAAx] prime d) (hdiv : Γ ⊢[PRAAx] dvd d q) :
    Γ ⊢[PRAAx] primeSample q ordinal c K p d a b tpos tneg den ≐ qzero :=
  zero_at_multiple q ordinal c K p d a b tpos tneg den d hq hi hp hdiv (dvd_self' (prime_eq_succ_pred hp))

private theorem zero_stride_row (q ordinal c K p d a b tpos tneg den i : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hi : Γ ⊢[PRAAx] lt ordinal (count q))
    (hp : Γ ⊢[PRAAx] prime d) (hdiv : Γ ⊢[PRAAx] dvd d q) :
    Γ ⊢[PRAAx] inst2 (strideBody body) i (pairT d (prefixData q ordinal c K p a b tpos tneg den)) ≐ qzero := by
  let N := d*succ i
  let hd := prime_eq_succ_pred hp
  let X := prefixData q ordinal c K p a b tpos tneg den
  have hN : Γ ⊢[PRAAx] dvd d N := dvd_of_eq' hd (.eqRefl N)
  have hzero := zero_at_multiple q ordinal c K p d a b tpos tneg den N hq hi hp hdiv hN
  have er := source_row q ordinal c K p a b tpos tneg den (pred N) hq
  have es : Γ ⊢[PRAAx] primeSample q ordinal c K p (succ (pred N)) a b tpos tneg den ≐
      primeSample q ordinal c K p N a b tpos tneg den := by
    ipra_congr (primeSample (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)
      (var 6) (var 7) (var 8) (var 9) (var 10) : PTm 11)
      with [.eqRefl q,.eqRefl ordinal,.eqRefl c,.eqRefl K,.eqRefl p,successor_stride d i hd,
        .eqRefl a,.eqRefl b,.eqRefl tpos,.eqRefl tneg,.eqRefl den]
  exact (stride_at body d i X).eqTrans
    ((qadd_congr (.eqRefl _) (er.eqTrans (es.eqTrans hzero))).eqTrans (qzero_add _ qzero_canonical))

theorem dividing_prime_removed_zero (L q ordinal c K p d a b tpos tneg den : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hi : Γ ⊢[PRAAx] lt ordinal (count q))
    (hp : Γ ⊢[PRAAx] prime d) (hdiv : Γ ⊢[PRAAx] dvd d q) :
    Γ ⊢[PRAAx] removedPrefix L q d ordinal c K p a b tpos tneg den ≐ qzero := by
  refine sum_zero_of_terms (strideBody body) L (pairT d (prefixData q ordinal c K p a b tpos tneg den))
    (.allI (.impI ?_))
  let sh (v : PTm n) := Syn.shift v
  let i : PTm (n+1) := var 0
  let Δ := lt i (sh L) :: Γ.map Fm.shift
  have hqs : Δ ⊢[PRAAx] sh q ≐ succ (pred (sh q)) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,Fm.subst_eq,PTm.subst_pred,ConciseIPRA.PTm.subst_succ] using hq.shift.wk
  have his : Δ ⊢[PRAAx] lt (sh ordinal) (count (sh q)) := by simpa [Δ,sh,Fm.shift,Syn.shift] using hi.shift.wk
  have hps : Δ ⊢[PRAAx] prime (sh d) := by simpa [Δ,sh,Fm.shift,Syn.shift] using hp.shift.wk
  have hdivs : Δ ⊢[PRAAx] dvd (sh d) (sh q) := by simpa [Δ,sh,Fm.shift,Syn.shift] using hdiv.shift.wk
  simpa only [Δ,sh,i,Syn.shift,subst_prefixData,subst_pairT] using
    zero_stride_row (sh q) (sh ordinal) (sh c) (sh K) (sh p) (sh d) (sh a) (sh b) (sh tpos) (sh tneg)
      (sh den) i hqs his hps hdivs

/-- When the prime is already in the modulus, the two actual aligned
prefixes have exactly the same Gaussian rational value. -/
theorem dividing_prime_prefix_exact (L q ordinal c K p d a b tpos tneg den : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hi : Γ ⊢[PRAAx] lt ordinal (count q))
    (hp : Γ ⊢[PRAAx] prime d) (hdiv : Γ ⊢[PRAAx] dvd d q) :
    Γ ⊢[PRAAx] shortPrefix (d*L) q ordinal c K p a b tpos tneg den ≐
      shortPrefix (d*L) (q*d) (changedIndex q (q*d) ordinal) c K p a b tpos tneg den := by
  let y := shortPrefix (d*L) (q*d) (changedIndex q (q*d) ordinal) c K p a b tpos tneg den
  have hy : Γ ⊢[PRAAx] canonical y := GaussianRationalFiniteSum.sum_canonical body (d*L)
    (prefixData (q*d) (changedIndex q (q*d) ordinal) c K p a b tpos tneg den)
  have e := aligned_prefix_partition L q d ordinal c K p a b tpos tneg den hq hp hi
  have er := dividing_prime_removed_zero L q ordinal c K p d a b tpos tneg den hq hi hp hdiv
  exact e.eqTrans ((qadd_congr (.eqRefl y) er).eqTrans (qadd_zero_right y hy))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelRepeatedPrime
