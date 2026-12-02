import IPRADerivations.Foundations.RuntimePermutationDeletion

/-!
# Inverse of an actual numerical permutation

Search each target digit in the word. The existing permutation sum proves
that the equality indicator has total one, and the permutation checker
proves that the witness is unique. Encode the resulting inverse sequence
in the same radix and transport the involution to retained ranks.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.Foundations.RuntimePermutationInverse

open_ipra
open RuntimePermutationWords (digit subst_digit horizon permutationBit word subst_word encode tuple
  range distinct words position subst_position)
open RuntimeAdjacentPermutationSwap (digit_congr)
open RuntimePermutationSums (reader total ordinary read reader_at)
open MasterCertificate (entry sequence sequence_length sequence_decode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem shift_word_bound (m w : PTm n) (h : Γ ⊢[PRAAx] lt w (horizon m)) :
    Γ.map Fm.shift ⊢[PRAAx] lt (Syn.shift w) (horizon (Syn.shift m)) := by
  simpa only [Syn.shift,RuntimePermutationWords.subst_horizon] using Order.shift_lt h

def targetTest : PTm 2 := eqb (var 1) (var 0)

def preimage (m w i : PTm n) : PTm n :=
  BoundedReflection.wit (reader targetTest) m (RuntimePermutationSums.data m w i)
ipra_subst preimage [BoundedReflection.wit]

theorem preimage_spec (m w i : PTm n) (hw : Γ ⊢[PRAAx] lt w (horizon m))
    (hp : Γ ⊢[PRAAx] permutationBit m w ≐ one) (hi : Γ ⊢[PRAAx] lt i m) : Γ ⊢[PRAAx]
    lt (preimage m w i) m ⋏ digit m w (preimage m w i) ≐ i := by
  let f := reader targetTest
  let x := RuntimePermutationSums.data m w i
  have hit : Γ ⊢[PRAAx] total targetTest m w i ≐ one :=
    (RuntimePermutationSums.permutation_sum targetTest m w i hw hp).eqTrans (InjectionCount.delta_one hi)
  have bit : Γ ⊢[PRAAx] BoundedReflection.exB f m x ≐ one := by
    refine .orE (BoundedReflection.ex_cases f m x) ?_ Prf.hyp0
    have hzero : (BoundedReflection.exB f m x ≐ zero) :: Γ ⊢[PRAAx]
        total targetTest m w i ≐ zero := by
      apply sum_zero_of_bounded
      refine .allI (.impI ?_)
      have hs : ((BoundedReflection.exB f m x ≐ zero) :: Γ).map Fm.shift ⊢[PRAAx]
          BoundedReflection.exB f (Syn.shift m) (Syn.shift x) ≐ zero := by
        simpa [Fm.shift,Syn.shift] using
          (Prf.hyp0 : (BoundedReflection.exB f m x ≐ zero) :: Γ ⊢[PRAAx] _).shift
      exact BoundedReflection.ex_none (f := f) hs.wk Prf.hyp0
    exact .botE _ (succ_ne_zero (hit.wk.eqSymm.eqTrans hzero))
  have found := BoundedReflection.ex_elim (f := f) bit
  have entry := reader_at (Γ := Γ) targetTest m w i (preimage m w i)
  have hn : Γ ⊢[PRAAx] neg (read targetTest m w i (preimage m w i) ≐ zero) :=
    .impI (.impE found.andE₂.wk (entry.wk.eqTrans Prf.hyp0))
  have ne : Γ ⊢[PRAAx] neg (eqb i (digit m w (preimage m w i)) ≐ zero) := by
    simpa only [RuntimePermutationSums.read,targetTest,inst2,subst_eqb,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one] using hn
  exact .andI found.andE₁ (AnalyticNumberTheory.Valuation.eq_of_eqb_ne ne).eqSymm

theorem digit_injective (m w i j : PTm n) (hp : Γ ⊢[PRAAx] permutationBit m w ≐ one)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m)
    (h : Γ ⊢[PRAAx] digit m w i ≐ digit m w j) : Γ ⊢[PRAAx] i ≐ j := by
  refine .orE (eq_or_ne i j) Prf.hyp0 ?_
  exact .botE _ (.impE (RuntimePermutationDeletion.digits_different m w i j hp.wk hi.wk hj.wk Prf.hyp0) h.wk)

theorem preimage_left (m w i : PTm n) (hw : Γ ⊢[PRAAx] lt w (horizon m))
    (hp : Γ ⊢[PRAAx] permutationBit m w ≐ one) (hi : Γ ⊢[PRAAx] lt i m) : Γ ⊢[PRAAx]
    preimage m w (digit m w i) ≐ i := by
  have h := preimage_spec m w (digit m w i) hw hp (RuntimePermutationWords.digit_bound _ _ _ hi)
  exact digit_injective _ _ _ _ hp h.andE₁ hi h.andE₂

def inverseBody : PTm 2 := preimage (sndT (var 1)) (fstT (var 1)) (var 0)
def inverseTuple (m w : PTm n) : PTm n := sequence inverseBody m (RuntimePermutationWords.data m w)
def inverse (m w : PTm n) : PTm n := encode (inverseTuple m w) m
ipra_subst inverseTuple
ipra_subst inverse

theorem inverse_body_at (m w i : PTm n) : Γ ⊢[PRAAx]
    inst2 inverseBody i (RuntimePermutationWords.data m w) ≐ preimage m w i := by
  ipra_congr (preimage (var 0) (var 1) (var 2) : PTm 3) with
    [snd_pair w m, fst_pair w m, Prf.eqRefl i] using [inverseBody,RuntimePermutationWords.data,inst2]

theorem inverse_lookup (m w i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) : Γ ⊢[PRAAx]
    entry (inverseTuple m w) i ≐ preimage m w i :=
  (sequence_decode inverseBody hi).eqTrans (inverse_body_at m w i)

theorem inverse_range (m w : PTm n) (hw : Γ ⊢[PRAAx] lt w (horizon m))
    (hp : Γ ⊢[PRAAx] permutationBit m w ≐ one) : Γ ⊢[PRAAx] range (inverseTuple m w) m := by
  refine .allI (.impI ?_)
  have ws := shift_word_bound m w hw
  have ps : Γ.map Fm.shift ⊢[PRAAx] permutationBit (Syn.shift m) (Syn.shift w) ≐ one := by
    simpa only [Fm.shift,Fm.subst_eq,RuntimePermutationWords.subst_permutationBit,Syn.shift,
      ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using hp.shift
  have e := lt_congr (inverse_lookup (Syn.shift m) (Syn.shift w) (var 0) Prf.hyp0).eqSymm
    (.eqRefl _) (preimage_spec (Syn.shift m) (Syn.shift w) (var 0) ws.wk ps.wk Prf.hyp0).andE₁
  simpa only [Syn.shift,subst_inverseTuple] using e

theorem inverse_digit (m w i : PTm n) (hw : Γ ⊢[PRAAx] lt w (horizon m))
    (hp : Γ ⊢[PRAAx] permutationBit m w ≐ one) (hi : Γ ⊢[PRAAx] lt i m) : Γ ⊢[PRAAx]
    digit m (inverse m w) i ≐ preimage m w i :=
  (RuntimePermutationWords.encode_decode _ _ _ (inverse_range m w hw hp) hi).eqTrans (inverse_lookup _ _ _ hi)

theorem digit_inverse_left (m w i : PTm n) (hw : Γ ⊢[PRAAx] lt w (horizon m))
    (hp : Γ ⊢[PRAAx] permutationBit m w ≐ one) (hi : Γ ⊢[PRAAx] lt i m) : Γ ⊢[PRAAx]
    digit m (inverse m w) (digit m w i) ≐ i :=
  (inverse_digit m w _ hw hp (RuntimePermutationWords.digit_bound _ _ _ hi)).eqTrans (preimage_left m w i hw hp hi)

theorem digit_inverse_right (m w i : PTm n) (hw : Γ ⊢[PRAAx] lt w (horizon m))
    (hp : Γ ⊢[PRAAx] permutationBit m w ≐ one) (hi : Γ ⊢[PRAAx] lt i m) : Γ ⊢[PRAAx]
    digit m w (digit m (inverse m w) i) ≐ i :=
  (digit_congr (.eqRefl _) (.eqRefl _) (inverse_digit m w i hw hp hi)).eqTrans
    (preimage_spec m w i hw hp hi).andE₂

theorem inverse_bound (m w : PTm n) (hw : Γ ⊢[PRAAx] lt w (horizon m))
    (hp : Γ ⊢[PRAAx] permutationBit m w ≐ one) : Γ ⊢[PRAAx] lt (inverse m w) (horizon m) :=
  RuntimePermutationWords.encode_bound _ _ (inverse_range m w hw hp)

theorem preimage_injective (m w i j : PTm n) (hw : Γ ⊢[PRAAx] lt w (horizon m))
    (hp : Γ ⊢[PRAAx] permutationBit m w ≐ one)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m)
    (h : Γ ⊢[PRAAx] preimage m w i ≐ preimage m w j) : Γ ⊢[PRAAx] i ≐ j :=
  (preimage_spec m w i hw hp hi).andE₂.eqSymm.eqTrans
    ((digit_congr (.eqRefl _) (.eqRefl _) h).eqTrans (preimage_spec m w j hw hp hj).andE₂)

theorem inverse_tuple (m w : PTm n) (hw : Γ ⊢[PRAAx] lt w (horizon m))
    (hp : Γ ⊢[PRAAx] permutationBit m w ≐ one) : Γ ⊢[PRAAx] tuple (inverseTuple m w) m := by
  refine .andI (sequence_length _ _ _) (.andI (inverse_range m w hw hp) ?_)
  refine .allI (.impI (.allI (.impI (.impI ?_))))
  let m' := Syn.shift (Syn.shift m)
  let w' := Syn.shift (Syn.shift w)
  let j : PTm (n + 2) := var 0
  let i : PTm (n + 2) := var 1
  have ws := shift_word_bound _ _ (shift_word_bound m w hw)
  have ps : (Γ.map Fm.shift).map Fm.shift ⊢[PRAAx] permutationBit m' w' ≐ one := by
    simpa only [m',w',Fm.shift,Fm.subst_eq,RuntimePermutationWords.subst_permutationBit,Syn.shift,
      ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using hp.shift.shift
  let Δ := (entry (inverseTuple m' w') i ≐ entry (inverseTuple m' w') j) ::
    lt j i :: lt i m' :: (Γ.map Fm.shift).map Fm.shift
  have ij : Δ ⊢[PRAAx] lt j i := Prf.hyp1
  have iBound : lt j i :: lt i m' :: (Γ.map Fm.shift).map Fm.shift ⊢[PRAAx] lt i m' := Prf.hyp1
  have hi : Δ ⊢[PRAAx] lt i m' := iBound.wk
  have hj := lt_of_lt_of_le ij (le_of_lt hi)
  have e := (inverse_lookup m' w' i hi).eqSymm.eqTrans (Prf.hyp0.eqTrans (inverse_lookup m' w' j hj))
  have absurd : Δ ⊢[PRAAx] Fm.bot :=
    lt_irrefl _ _ (lt_congr (.eqRefl _) (preimage_injective m' w' i j ws.wk.wk.wk ps.wk.wk.wk hi hj e) ij)
  simpa only [Δ,m',w',i,j,RuntimePermutationWords.distinctFrom,List.map_cons,Fm.shift,Fm.subst_imp,Fm.subst_eq,subst_lt,
    MasterCertificate.subst_entry,subst_inverseTuple,Syn.shift,Syn.subst_var,Fin.succ_zero_eq_one] using absurd

theorem inverse_valid (m w : PTm n) (hw : Γ ⊢[PRAAx] lt w (horizon m))
    (hp : Γ ⊢[PRAAx] permutationBit m w ≐ one) : Γ ⊢[PRAAx] permutationBit m (inverse m w) ≐ one :=
  (RuntimePermutationWords.checker_reflection m (inverse m w)).iffMpr
    (RuntimePermutationWords.encoded_tuple _ _ (inverse_tuple m w hw hp))

theorem inverse_congr {m m' w w' : PTm n} (hm : Γ ⊢[PRAAx] m ≐ m') (hw : Γ ⊢[PRAAx] w ≐ w') :
    Γ ⊢[PRAAx] inverse m w ≐ inverse m' w' := by
  ipra_congr (inverse (var 0) (var 1) : PTm 2) with [hm, hw]

theorem inverse_involution (m w : PTm n) (hw : Γ ⊢[PRAAx] lt w (horizon m))
    (hp : Γ ⊢[PRAAx] permutationBit m w ≐ one) : Γ ⊢[PRAAx] inverse m (inverse m w) ≐ w := by
  have hb := inverse_bound m w hw hp
  have hq := inverse_valid m w hw hp
  refine RuntimePermutationWords.word_unique _ _ _ (inverse_bound _ _ hb hq) hw (.allI (.impI ?_))
  let m' := Syn.shift m
  let w' := Syn.shift w
  let j : PTm (n + 1) := var 0
  let Δ := lt j m' :: Γ.map Fm.shift
  have hj : Δ ⊢[PRAAx] lt j m' := Prf.hyp0
  have ws : Δ ⊢[PRAAx] lt w' (horizon m') := by
    simpa only [m',w',Syn.shift,RuntimePermutationWords.subst_horizon] using (Order.shift_lt hw).wk
  have ps : Δ ⊢[PRAAx] permutationBit m' w' ≐ one := by
    simpa only [m',w',Fm.shift,Fm.subst_eq,RuntimePermutationWords.subst_permutationBit,Syn.shift,
      ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using hp.shift.wk
  have eq := digit_inverse_left m' (inverse m' w') (digit m' w' j)
    (inverse_bound _ _ ws ps) (inverse_valid _ _ ws ps) (RuntimePermutationWords.digit_bound _ _ _ hj)
  have digitEq := (digit_congr (.eqRefl _) (.eqRefl _) (digit_inverse_left m' w' j ws ps hj)).eqSymm.eqTrans eq
  have e := (RuntimePermutationWords.word_lookup _ _ _ hj).eqTrans
    (digitEq.eqTrans (RuntimePermutationWords.word_lookup _ _ _ hj).eqSymm)
  simpa only [Δ,j,m',w',Syn.shift,subst_inverse,subst_word] using e

def inverseRank (m t : PTm n) : PTm n := position (inverseTuple m (entry (words m) t)) m
ipra_subst inverseRank

theorem rank_transport (m t : PTm n) (ht : Γ ⊢[PRAAx] lt t (RuntimePermutationWords.count m)) : Γ ⊢[PRAAx]
    lt (inverseRank m t) (RuntimePermutationWords.count m) ⋏
      entry (words m) (inverseRank m t) ≐ inverse m (entry (words m) t) :=
  RuntimePermutationWords.listed _ _
    (inverse_tuple _ _ (RuntimePermutationWords.retained_bound _ _ ht)
      ((RuntimePermutationWords.checker_reflection _ _).iffMpr (RuntimePermutationWords.retained_valid _ _ ht)))

theorem rank_involution (m t : PTm n) (ht : Γ ⊢[PRAAx] lt t (RuntimePermutationWords.count m)) : Γ ⊢[PRAAx]
    inverseRank m (inverseRank m t) ≐ t := by
  have first := rank_transport m t ht
  have next := rank_transport m (inverseRank m t) first.andE₁
  apply RuntimePermutationWords.retained_position_unique _ _ _ next.andE₁ ht
  exact next.andE₂.eqTrans ((inverse_congr (.eqRefl _) first.andE₂).eqTrans
    (inverse_involution _ _ (RuntimePermutationWords.retained_bound _ _ ht)
      ((RuntimePermutationWords.checker_reflection _ _).iffMpr (RuntimePermutationWords.retained_valid _ _ ht))))

end LeanProofs.IPRA.Foundations.RuntimePermutationInverse
