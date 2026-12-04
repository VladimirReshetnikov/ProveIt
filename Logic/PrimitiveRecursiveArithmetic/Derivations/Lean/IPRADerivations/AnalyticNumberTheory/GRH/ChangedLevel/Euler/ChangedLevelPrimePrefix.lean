import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Characters.ChangedLevelCharacterSamples
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalMultiples

/-!
# The literal subtraction of multiples at a single prime

In the original divisor prefix, the rows retained by the induced
character at q*d and the rows divisible by d give a partition.
On a prefix of length d*L, the omitted part is the stride fold of
length L, with the original sampled weights and phase clocks.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelPrimePrefix

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq' coprime_mul eq_one_of_coprime_dvd gcd_comm_one)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (rem_lt' gcd_rem cop_left cop_right)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open GaussianRationalHorner (qadd qmul qzero qmul_canonical canonical_congr positive_product)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qmul_zero_left qzero_add)
open GaussianReciprocalHorner (qadd_zero_right)
open GaussianRationalFiniteSum (sum addBody sum_add termsEqual inst2_addBody)
open GaussianRationalMultiples (strideBody multipleBody multipleBit bit_at sum_multiples)
open GaussianRationalBlockSums (mask_kept mask_zero)
open CorrectedCharacterScheduledTail (tableData body_at)
open CorrectedCharacterWeightedTail (body)
open ComplexQuarticVariation (weightedPhase)
open NonprincipalExponentCoefficient (valueRow valueTable)
open GeneratedExponentTables (block count)
open RawCharacterVerifier (nonzeroT)
open ChangedLevelExponentPacket (changedIndex)
open ChangedLevelExponentPacketValidity (subst_changedRaw source_support_at sourceDigit_read)
open ChangedLevelCharacterSamples (sample induced_sample table_sample_at)
open RawCharacterPrunedSampling (shortPrefix)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def prefixData (q ordinal c K p a b tpos tneg den : PTm n) : PTm n :=
  let T := entry (block q) ordinal
  tableData (valueTable (sndT T) q (fstT T) c) q K p a b tpos tneg den

ipra_subst prefixData

def removedPrefix (L q d ordinal c K p a b tpos tneg den : PTm n) : PTm n :=
  sum (strideBody body) L (pairT d (prefixData q ordinal c K p a b tpos tneg den))

ipra_subst removedPrefix

private theorem subst_changedIndex {k : ℕ} (σ : Fin n → PTm k) (q Q ordinal : PTm n) :
    Syn.subst σ (changedIndex q Q ordinal) =
      changedIndex (Syn.subst σ q) (Syn.subst σ Q) (Syn.subst σ ordinal) := by
  simp only [changedIndex,GeneratedExponentTables.indexOfRaw,LeanProofs.IPRA.Foundations.FilteredEnumeration.rank,
    subst_ap2,subst_changedRaw]

theorem source_sample_zero (q ordinal c N : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hi : Γ ⊢[PRAAx] lt ordinal (count q))
    (h : Γ ⊢[PRAAx] neg (gcd N q ≐ one)) : Γ ⊢[PRAAx] sample q ordinal c N ≐ qzero := by
  let T := entry (block q) ordinal
  let r := rem N q
  let C := sndT T
  have hr : Γ ⊢[PRAAx] lt r q := rem_lt' hq N
  have hc : Γ ⊢[PRAAx] neg (gcd r q ≐ one) := .impI (.impE h.wk ((gcd_rem hq N).wk.eqSymm.eqTrans Prf.hyp0))
  have digit := sourceDigit_read q ordinal r hi hr
  have bit : Γ ⊢[PRAAx] nonzeroT (entry C r) ≐ zero :=
    (congrMonus (.eqRefl one) (Common.congrEqb digit (.eqRefl zero))).eqTrans
      ((source_support_at q ordinal r hi hr).eqTrans (eqb_of_ne hc))
  have hpoint : Γ ⊢[PRAAx] StandardGaussianFiniteFolds.naturalPoint (nonzeroT (entry C r)) ≐ qzero := by
    change Γ ⊢[PRAAx] StandardGaussianFiniteFolds.naturalPoint (nonzeroT (entry C r)) ≐
      StandardGaussianFiniteFolds.naturalPoint zero
    ipra_congr (StandardGaussianFiniteFolds.naturalPoint (var 0) : PTm 1)
      with [bit] using [NonprincipalExponentCoefficient.subst_naturalPoint]
  exact (qmul_congr hpoint (.eqRefl _)).eqTrans (qmul_zero_left _)

private theorem target_row (q Q ordinal c K p a b tpos tneg den i : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q))
    (hdiv : Γ ⊢[PRAAx] dvd q Q) (hi : Γ ⊢[PRAAx] lt ordinal (count q)) :
    Γ ⊢[PRAAx] inst2 body i (prefixData Q (changedIndex q Q ordinal) c K p a b tpos tneg den) ≐
      qmul (sel (eqb (gcd (succ i) Q) one) (sample q ordinal c (succ i)) qzero)
        (weightedPhase K p a b tpos tneg den (succ i)) := by
  let T := entry (block Q) (changedIndex q Q ordinal)
  have left := body_at (Γ := Γ) (valueTable (sndT T) Q (fstT T) c) Q K p a b tpos tneg den i
  have digit := (table_sample_at Q (changedIndex q Q ordinal) c (succ i) hQ).eqTrans
    (induced_sample q Q ordinal c (succ i) hq hQ hdiv hi)
  exact left.eqTrans (qmul_congr digit (.eqRefl _))

theorem source_row (q ordinal c K p a b tpos tneg den i : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) :
    Γ ⊢[PRAAx] inst2 body i (prefixData q ordinal c K p a b tpos tneg den) ≐
      qmul (sample q ordinal c (succ i)) (weightedPhase K p a b tpos tneg den (succ i)) := by
  let T := entry (block q) ordinal
  exact (body_at (valueTable (sndT T) q (fstT T) c) q K p a b tpos tneg den i).eqTrans
    (qmul_congr (table_sample_at q ordinal c (succ i) hq) (.eqRefl _))

private theorem coprime_right {N d : PTm n} (hp : Γ ⊢[PRAAx] prime d)
    (hN : Γ ⊢[PRAAx] N ≐ succ (pred N)) (h : Γ ⊢[PRAAx] neg (dvd d N)) :
    Γ ⊢[PRAAx] gcd N d ≐ one :=
  gcd_comm_one hN (gcd_prime hp h)

private theorem nonunit_multiple {N q d : PTm n}
    (hp : Γ ⊢[PRAAx] prime d) (hd : Γ ⊢[PRAAx] dvd d N) :
    Γ ⊢[PRAAx] neg (gcd N (q*d) ≐ one) := by
  have hpos := prime_eq_succ_pred hp
  refine .impI ?_
  have cop : (gcd N (q*d) ≐ one) :: Γ ⊢[PRAAx] gcd N d ≐ one := cop_right hpos.wk Prf.hyp0
  have dOne := eq_one_of_coprime_dvd hpos.wk (gcd_comm_one hpos.wk cop) hd.wk
  exact lt_irrefl one _ (lt_congr (.eqRefl _) dOne hp.andE₁.wk)

private theorem term_split (q d ordinal c K p a b tpos tneg den i : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hp : Γ ⊢[PRAAx] prime d)
    (hi : Γ ⊢[PRAAx] lt ordinal (count q)) :
    Γ ⊢[PRAAx] inst2 body i (prefixData q ordinal c K p a b tpos tneg den) ≐
      qadd (inst2 body i (prefixData (q*d) (changedIndex q (q*d) ordinal) c K p a b tpos tneg den))
        (inst2 (multipleBody body) i (pairT d (prefixData q ordinal c K p a b tpos tneg den))) := by
  let N := succ i
  let Q := q*d
  let X := prefixData q ordinal c K p a b tpos tneg den
  let Y := prefixData Q (changedIndex q Q ordinal) c K p a b tpos tneg den
  have hQ := Common.pos_of_one_le (positive_product q d (Common.one_le_of_pos hq)
    (Common.one_le_of_pos (prime_eq_succ_pred hp)))
  have hdiv : Γ ⊢[PRAAx] dvd q Q := dvd_of_eq' hq (.eqRefl Q)
  have eqX := source_row q ordinal c K p a b tpos tneg den i hq
  have eqY := target_row q Q ordinal c K p a b tpos tneg den i hq hQ hdiv hi
  have hx := canonical_congr eqX (qmul_canonical _ _)
  have hy := canonical_congr eqY (qmul_canonical _ _)
  refine .orE (eq_or_ne (rem N d) zero) ?_ ?_
  · have bit : ((rem N d ≐ zero) :: Γ) ⊢[PRAAx] neg (inst2 multipleBit i d ≐ zero) := by
      rw [bit_at]
      have e := eqb_of_eq (Prf.hyp0 : ((rem N d ≐ zero) :: Γ) ⊢[PRAAx] rem N d ≐ zero)
      exact .impI (succ_ne_zero' _ (e.wk.eqSymm.eqTrans Prf.hyp0))
    have no : (rem N d ≐ zero) :: Γ ⊢[PRAAx] neg (gcd N Q ≐ one) := nonunit_multiple hp.wk Prf.hyp0
    have result := eqY.wk.eqTrans ((qmul_congr (sel_zero (eqb_of_ne no)) (.eqRefl _)).eqTrans (qmul_zero_left _))
    exact ((qadd_congr result (mask_kept multipleBit body d X i bit)).eqTrans (qzero_add _ hx.wk)).eqSymm
  · let Δ := neg (rem N d ≐ zero) :: Γ
    have bit : Δ ⊢[PRAAx] inst2 multipleBit i d ≐ zero := by rw [bit_at]; exact eqb_of_ne Prf.hyp0
    have off := mask_zero multipleBit body d X i bit
    have yd : Δ ⊢[PRAAx] inst2 body i Y ≐ inst2 body i X := by
      refine .orE (eq_or_ne (gcd N q) one) ?_ ?_
      · have hnd : (gcd N q ≐ one) :: Δ ⊢[PRAAx] neg (dvd d N) := Prf.hyp1
        have cop := coprime_mul (Common.succ_pos i) Prf.hyp0 (coprime_right hp.wk.wk (Common.succ_pos i) hnd)
        exact eqY.wk.wk.eqTrans ((qmul_congr (sel_one (eqb_of_eq cop)) (.eqRefl _)).eqTrans eqX.wk.wk.eqSymm)
      · have no : neg (gcd N q ≐ one) :: Δ ⊢[PRAAx] neg (gcd N Q ≐ one) :=
          .impI (.impE Prf.hyp1 (cop_left hq.wk.wk.wk Prf.hyp0))
        have zero : neg (gcd N q ≐ one) :: Δ ⊢[PRAAx] sample q ordinal c N ≐ qzero :=
          source_sample_zero q ordinal c N hq.wk.wk hi.wk.wk Prf.hyp0
        exact (eqY.wk.wk.eqTrans ((qmul_congr (sel_zero (eqb_of_ne no)) (.eqRefl _)).eqTrans (qmul_zero_left _))).eqTrans
          (eqX.wk.wk.eqTrans ((qmul_congr zero (.eqRefl _)).eqTrans (qmul_zero_left _))).eqSymm
    exact ((qadd_congr (.eqRefl _) off).eqTrans ((qadd_zero_right _ hy.wk).eqTrans yd)).eqSymm

private def leftBody (f : PTm 2) : PTm 2 := inst2 f (var 0) (fstT (var 1))
private def rightBody (g : PTm 2) : PTm 2 := inst2 g (var 0) (sndT (var 1))

private theorem left_at (f : PTm 2) (i x y : PTm n) : Γ ⊢[PRAAx] inst2 (leftBody f) i (pairT x y) ≐ inst2 f i x := by
  have e : inst2 (leftBody f) i (pairT x y) = inst2 f i (fstT (pairT x y)) := by
    simp only [leftBody,inst2,Syn.subst_subst]
    congr 1
    funext v
    fin_cases v <;> simp
  rw [e]
  exact congrInst2 f (.eqRefl i) (fst_pair x y)

private theorem right_at (g : PTm 2) (i x y : PTm n) : Γ ⊢[PRAAx] inst2 (rightBody g) i (pairT x y) ≐ inst2 g i y := by
  have e : inst2 (rightBody g) i (pairT x y) = inst2 g i (sndT (pairT x y)) := by
    simp only [rightBody,inst2,Syn.subst_subst]
    congr 1
    funext v
    fin_cases v <;> simp
  rw [e]
  exact congrInst2 g (.eqRefl i) (snd_pair x y)

private theorem sum_left (f : PTm 2) (N x y : PTm n) :
    Γ ⊢[PRAAx] sum (leftBody f) N (pairT x y) ≐ sum f N x := by
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  simpa only [Syn.shift,subst_pairT] using left_at f (var 0) (Syn.shift x) (Syn.shift y)

private theorem sum_right (g : PTm 2) (N x y : PTm n) :
    Γ ⊢[PRAAx] sum (rightBody g) N (pairT x y) ≐ sum g N y := by
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  simpa only [Syn.shift,subst_pairT] using right_at g (var 0) (Syn.shift x) (Syn.shift y)

/-- At all shared clocks, the original divisor prefix is the original
induced prefix plus the exact reindexed fold on positive prime multiples. -/
theorem aligned_prefix_partition (L q d ordinal c K p a b tpos tneg den : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hp : Γ ⊢[PRAAx] prime d)
    (hi : Γ ⊢[PRAAx] lt ordinal (count q)) :
    Γ ⊢[PRAAx] shortPrefix (d*L) q ordinal c K p a b tpos tneg den ≐
      qadd (shortPrefix (d*L) (q*d) (changedIndex q (q*d) ordinal) c K p a b tpos tneg den)
        (removedPrefix L q d ordinal c K p a b tpos tneg den) := by
  let f := body
  let g := multipleBody body
  let N := d*L
  let X := prefixData q ordinal c K p a b tpos tneg den
  let Y := prefixData (q*d) (changedIndex q (q*d) ordinal) c K p a b tpos tneg den
  let Z := pairT d X
  have hsum : Γ ⊢[PRAAx] sum f N X ≐ sum (GaussianRationalFiniteSum.addBody (leftBody f) (rightBody g)) N (pairT Y Z) := by
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    let sh (u : PTm n) := Syn.shift u
    let i : PTm (n+1) := var 0
    let Δ := lt i (sh N) :: Γ.map Fm.shift
    have hqs : Δ ⊢[PRAAx] sh q ≐ succ (pred (sh q)) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,Fm.subst_eq,PTm.subst_pred,ConciseIPRA.PTm.subst_succ] using hq.shift.wk
    have hps : Δ ⊢[PRAAx] prime (sh d) := by simpa [Δ,sh,Fm.shift,Syn.shift] using hp.shift.wk
    have his : Δ ⊢[PRAAx] lt (sh ordinal) (count (sh q)) := by simpa [Δ,sh,Fm.shift,Syn.shift] using hi.shift.wk
    have h := term_split (sh q) (sh d) (sh ordinal) (sh c) (sh K) (sh p) (sh a) (sh b)
      (sh tpos) (sh tneg) (sh den) i hqs hps his
    have hread : Δ ⊢[PRAAx] inst2 (GaussianRationalFiniteSum.addBody (leftBody f) (rightBody g)) i (pairT (sh Y) (sh Z)) ≐
        qadd (inst2 f i (sh Y)) (inst2 g i (sh Z)) := by
      rw [GaussianRationalFiniteSum.inst2_addBody]
      exact qadd_congr (left_at f i (sh Y) (sh Z)) (right_at g i (sh Y) (sh Z))
    simpa only [Δ,sh,i,N,X,Y,Z,f,g,Syn.shift,subst_pairT,subst_prefixData,subst_changedIndex,PTm.subst_mul] using
      (h.eqTrans (by
        simpa only [Δ,sh,i,X,Y,Z,f,g,Syn.shift,subst_pairT,subst_prefixData,subst_changedIndex,PTm.subst_mul]
          using hread.eqSymm))
  have hremoved := sum_multiples (Γ := Γ) body d L X (prime_eq_succ_pred hp)
  exact hsum.eqTrans ((GaussianRationalFiniteSum.sum_add (leftBody f) (rightBody g) N (pairT Y Z)).eqTrans
    (qadd_congr (sum_left f N Y Z) ((sum_right g N Y Z).eqTrans hremoved)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelPrimePrefix
