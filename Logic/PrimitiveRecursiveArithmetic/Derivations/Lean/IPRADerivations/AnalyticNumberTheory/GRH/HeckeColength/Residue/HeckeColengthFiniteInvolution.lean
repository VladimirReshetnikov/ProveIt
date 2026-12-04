import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Residue.ModArith
import IPRADerivations.Foundations.RuntimePermutationSums

/-!
# Reindex a natural finite sum by a bounded involution

The bounded involution produces an actual numerical permutation word.
The natural sum over that word is the ordinary finite sum.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthFiniteInvolution

open_ipra exports
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_length sequence_decode subst_sequence)
open LeanProofs.IPRA.Foundations.RuntimePermutationSums (reader reader_at total permutation_sum)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords
  (encode subst_encode encode_bound encode_decode encoded_tuple checker_reflection)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

set_option autoImplicit false
set_option maxHeartbeats 360000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The program stays within the bounded interval and its second
application returns the original index. -/
def boundedInvolution (p : PTm 2) (N x : PTm k) : Fm PTm k :=
  .all (lt (var 0) (Syn.shift N) ⟶
    lt (inst2 p (var 0) (Syn.shift x)) (Syn.shift N) ⋏
      (inst2 p (inst2 p (var 0) (Syn.shift x)) (Syn.shift x) ≐ var 0))

ipra_subst boundedInvolution [subst_inst2, Syn.subst_shift, Syn.shift_subst]

/-- The selected index is live, and a second program recovers the
original index. The two programs may be different. -/
def boundedLeftInverse (p inverse : PTm 2) (N x : PTm k) : Fm PTm k :=
  .all (lt (var 0) (Syn.shift N) ⟶
    lt (inst2 p (var 0) (Syn.shift x)) (Syn.shift N) ⋏
      (inst2 inverse (inst2 p (var 0) (Syn.shift x)) (Syn.shift x) ≐ var 0))

ipra_subst boundedLeftInverse [subst_inst2, Syn.subst_shift, Syn.shift_subst]

theorem bounded_left_inverse_at (p inverse : PTm 2) (N x i : PTm k)
    (h : Γ ⊢[PRAAx] boundedLeftInverse p inverse N x) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] lt (inst2 p i x) N ⋏ (inst2 inverse (inst2 p i x) x ≐ i) := by
  have rule : Γ ⊢[PRAAx] lt i N ⟶ lt (inst2 p i x) N ⋏ (inst2 inverse (inst2 p i x) x ≐ i) := by
    ipra_simpa_inst [boundedLeftInverse, Fm.subst_imp, Fm.subst_and, Fm.subst_eq, subst_lt, subst_inst2] using
      Prf.allE i h
  exact rule.impE hi

theorem bounded_involution_at (p : PTm 2) (N x i : PTm k)
    (h : Γ ⊢[PRAAx] boundedInvolution p N x) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] lt (inst2 p i x) N ⋏ (inst2 p (inst2 p i x) x ≐ i) :=
  bounded_left_inverse_at p p N x i h hi

/-- Read the second body at the index selected by the first. -/
def involutionMappedBody (f p : PTm 2) : PTm 2 :=
  inst2 f (inst2 p (var 0) (var 1)) (var 1)

theorem involution_mapped_at (f p : PTm 2) (i x : PTm k) :
    inst2 (involutionMappedBody f p) i x = inst2 f (inst2 p i x) x := by
  change Syn.subst ![i,x] (involutionMappedBody f p) = _
  simp only [involutionMappedBody, subst_inst2, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]

private theorem permutation_range (p inverse : PTm 2) (N x : PTm k)
    (h : Γ ⊢[PRAAx] boundedLeftInverse p inverse N x) :
    Γ ⊢[PRAAx] Foundations.RuntimePermutationWords.range (sequence p N x) N := by
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
  have h' : Δ ⊢[PRAAx] boundedLeftInverse p inverse (Syn.shift N) (Syn.shift x) := by
    simpa only [Δ, Fm.shift, Syn.shift, subst_boundedLeftInverse] using h.shift.wk
  have live : Δ ⊢[PRAAx] lt (var 0) (Syn.shift N) := Prf.hyp0
  simpa only [Δ, Syn.shift, subst_sequence] using
    lt_congr (sequence_decode p (x := Syn.shift x) live).eqSymm (.eqRefl _)
      (bounded_left_inverse_at p inverse (Syn.shift N) (Syn.shift x) (var 0) h' live).andE₁

private theorem permutation_distinct (p inverse : PTm 2) (N x : PTm k)
    (h : Γ ⊢[PRAAx] boundedLeftInverse p inverse N x) :
    Γ ⊢[PRAAx] Foundations.RuntimePermutationWords.distinct (sequence p N x) N := by
  refine .allI (.impI (.allI (.impI ?_)))
  let Δ := lt (var 0) (var 1) :: (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift).map Fm.shift
  let N' := Syn.shift (Syn.shift N)
  let x' := Syn.shift (Syn.shift x)
  have h' : Δ ⊢[PRAAx] boundedLeftInverse p inverse N' x' := by
    simpa only [Δ, N', x', Fm.shift, Syn.shift, subst_boundedLeftInverse] using h.shift.wk.shift.wk
  have hi : Δ ⊢[PRAAx] lt (var 1) N' := by
    simpa only [Δ, N', List.map_cons, Fm.shift, Syn.shift, subst_lt, Syn.subst_var, Fin.succ_zero_eq_one] using
      (Prf.hyp1 : Δ ⊢[PRAAx] (lt (var 0) (Syn.shift N)).shift)
  have hji : Δ ⊢[PRAAx] lt (var 0) (var 1) := Prf.hyp0
  have hj := lt_of_lt_of_le hji (le_of_lt hi)
  have no : Δ ⊢[PRAAx] neg (entry (sequence p N' x') (var 1) ≐ entry (sequence p N' x') (var 0)) := by
    refine .impI (.impE (Order.ne_symm (Common.ne_of_lt hji)).wk ?_)
    have eq := (sequence_decode p (x := x') hi).wk.eqSymm.eqTrans
      (Prf.hyp0.eqTrans (sequence_decode p (x := x') hj).wk)
    exact (bounded_left_inverse_at p inverse N' x' (var 1) h' hi).andE₂.wk.eqSymm.eqTrans
      ((congrInst2 inverse eq (.eqRefl x')).eqTrans (bounded_left_inverse_at p inverse N' x' (var 0) h' hj).andE₂.wk)
  simpa only [Δ, N', x', Syn.shift, subst_sequence, Syn.subst_var, Fin.succ_zero_eq_one] using no

/-- Reindex a finite natural sum by a bounded map with a computed
left inverse by forming its actual retained permutation code. -/
theorem sum_reindex_left_inverse (f p inverse : PTm 2) (N x : PTm k)
    (h : Γ ⊢[PRAAx] boundedLeftInverse p inverse N x) :
    Γ ⊢[PRAAx] ap2 (sumF (involutionMappedBody f p)) N x ≐ ap2 (sumF f) N x := by
  let A := sequence p N x
  let W := encode A N
  have r := permutation_range p inverse N x h
  have valid : Γ ⊢[PRAAx] Foundations.RuntimePermutationWords.tuple A N :=
    .andI (sequence_length p N x) (.andI r (permutation_distinct p inverse N x h))
  have bit := (checker_reflection N W).iffMpr (encoded_tuple A N valid)
  refine (sum_congr_bounded (involutionMappedBody f p) (reader f) x
    (Foundations.RuntimePermutationSums.data N W x) N (.allI (.impI ?_))).eqTrans
      (permutation_sum f N W x (encode_bound A N r) bit)
  let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
  let N' := Syn.shift N
  let x' := Syn.shift x
  let W' := encode (sequence p N' x') N'
  let i : PTm (k+1) := var 0
  have h' : Δ ⊢[PRAAx] boundedLeftInverse p inverse N' x' := by
    simpa only [Δ, N', x', Fm.shift, Syn.shift, subst_boundedLeftInverse] using h.shift.wk
  have live : Δ ⊢[PRAAx] lt i N' := Prf.hyp0
  have atDigit := (encode_decode (sequence p N' x') N' i (permutation_range p inverse N' x' h') live).eqTrans
    (sequence_decode p live)
  have read := (reader_at (Γ := Δ) f N' W' x' i).eqTrans (congrInst2 f atDigit (.eqRefl x'))
  rw [involution_mapped_at]
  simpa only [Δ, A, W, N', x', W', i, Syn.shift, subst_sequence, subst_encode,
    Foundations.RuntimePermutationSums.subst_data] using read.eqSymm

/-- A finite natural sum is unchanged by the literal bounded
involution, including an empty interval. -/
theorem sum_reindex_involution (f p : PTm 2) (N x : PTm k)
    (h : Γ ⊢[PRAAx] boundedInvolution p N x) :
    Γ ⊢[PRAAx] ap2 (sumF (involutionMappedBody f p)) N x ≐ ap2 (sumF f) N x :=
  sum_reindex_left_inverse f p p N x h

private def firstPart (f b : PTm 2) : PTm 2 := b * f
private def secondPart (f b : PTm 2) : PTm 2 := monus one b * f

private theorem first_part_at (f b : PTm 2) (i x : PTm k) :
    inst2 (firstPart f b) i x = inst2 b i x * inst2 f i x := by
  simp only [inst2, firstPart, PTm.subst_mul]

private theorem second_part_at (f b : PTm 2) (i x : PTm k) :
    inst2 (secondPart f b) i x = monus one (inst2 b i x) * inst2 f i x := by
  simp only [inst2, secondPart, PTm.subst_mul, PTm.subst_monus,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

/-- A Boolean mask chooses one representative of each involution
pair. If the two contributions cancel modulo the modulus, the whole
finite sum cancels modulo that modulus. -/
theorem rem_sum_zero_of_involution_pairs (f p b : PTm 2) (q N x : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (inv : Γ ⊢[PRAAx] boundedInvolution p N x)
    (mask : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      ((inst2 b (var 0) (Syn.shift x) ≐ zero) ⋎ (inst2 b (var 0) (Syn.shift x) ≐ one)) ⋏
      (inst2 b (inst2 p (var 0) (Syn.shift x)) (Syn.shift x) ≐ monus one (inst2 b (var 0) (Syn.shift x)))))
    (pairZero : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      rem (inst2 f (inst2 p (var 0) (Syn.shift x)) (Syn.shift x) + inst2 f (var 0) (Syn.shift x))
        (Syn.shift q) ≐ zero)) :
    Γ ⊢[PRAAx] rem (ap2 (sumF f) N x) q ≐ zero := by
  let L := firstPart f b
  let H := secondPart f b
  let J := involutionMappedBody H p
  have split : Γ ⊢[PRAAx] rem (ap2 (sumF f) N x) q ≐
      rem (ap2 (sumF L) N x + ap2 (sumF H) N x) q := by
    refine rem_sum_add f L H q N x x x hq (.allI (.impI ?_))
    let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
    let x' := Syn.shift x
    let q' := Syn.shift q
    let i : PTm (k+1) := var 0
    let u := inst2 b i x'
    let a := inst2 f i x'
    have live : Δ ⊢[PRAAx] lt i (Syn.shift N) := Prf.hyp0
    have bits := (mask.allOpen.wk.impE live).andE₁
    have coeffs : Δ ⊢[PRAAx] u + monus one u ≐ one := by
      refine .orE bits ?_ ?_
      · exact (congrAdd Prf.hyp0 ((congrMonus (.eqRefl one) Prf.hyp0).eqTrans (monus_zero one))).eqTrans (zero_add one)
      · exact (congrAdd Prf.hyp0 ((congrMonus (.eqRefl one) Prf.hyp0).eqTrans (monus_self one))).eqTrans (add_zero one)
    have eq : Δ ⊢[PRAAx] rem a q' ≐ rem (u*a + monus one u*a) q' :=
      congrAp2 remF (((congrMul coeffs (.eqRefl a)).eqTrans (one_mul a)).eqSymm.eqTrans (add_mul _ _ _)) (.eqRefl q')
    simpa only [Δ, L, H, x', q', i, u, a, first_part_at, second_part_at] using eq
  have reindexed : Γ ⊢[PRAAx] rem (ap2 (sumF L) N x + ap2 (sumF H) N x) q ≐
      rem (ap2 (sumF L) N x + ap2 (sumF J) N x) q :=
    congrAp2 remF (congrAdd (.eqRefl _) (sum_reindex_involution H p N x inv).eqSymm) (.eqRefl q)
  let Z : PTm 2 := zero
  have endSum : Γ ⊢[PRAAx] rem (ap2 (sumF Z) N x) q ≐
      rem (ap2 (sumF L) N x + ap2 (sumF J) N x) q := by
    refine rem_sum_add Z L J q N x x x hq (.allI (.impI ?_))
    let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
    let x' := Syn.shift x
    let q' := Syn.shift q
    let i : PTm (k+1) := var 0
    let t := inst2 p i x'
    let u := inst2 b i x'
    let v := inst2 b t x'
    let a := inst2 f i x'
    let c := inst2 f t x'
    have live : Δ ⊢[PRAAx] lt i (Syn.shift N) := Prf.hyp0
    have atMask := mask.allOpen.wk.impE live
    have complement : Δ ⊢[PRAAx] v ≐ monus one u := atMask.andE₂
    have cancel : Δ ⊢[PRAAx] rem (c+a) q' ≐ zero := pairZero.allOpen.wk.impE live
    have splitZero : Δ ⊢[PRAAx] rem (u*a + monus one v*c) q' ≐ zero := by
      refine .orE atMask.andE₁ ?_ ?_
      · have flip := complement.wk.eqTrans ((congrMonus (.eqRefl one) Prf.hyp0).eqTrans (monus_zero one))
        have low : (u ≐ zero) :: Δ ⊢[PRAAx] u*a ≐ zero := mul_eq_zero_of_left Prf.hyp0
        have high := mul_eq_zero_of_left (b := c) ((congrMonus (.eqRefl one) flip).eqTrans (monus_self one))
        exact (congrAp2 remF ((congrAdd low high).eqTrans (zero_add zero)) (.eqRefl q')).eqTrans (rem_zero q')
      · have flip := complement.wk.eqTrans ((congrMonus (.eqRefl one) Prf.hyp0).eqTrans (monus_self one))
        have low : (u ≐ one) :: Δ ⊢[PRAAx] u*a ≐ a := (congrMul Prf.hyp0 (.eqRefl a)).eqTrans (one_mul a)
        have high := (congrMul ((congrMonus (.eqRefl one) flip).eqTrans (monus_zero one)) (.eqRefl c)).eqTrans (one_mul c)
        exact (congrAp2 remF ((congrAdd low high).eqTrans (add_comm a c)) (.eqRefl q')).eqTrans cancel.wk
    change Δ ⊢[PRAAx] rem (inst2 Z i x') q' ≐
      rem (inst2 (firstPart f b) i x' + inst2 (involutionMappedBody (secondPart f b) p) i x') q'
    have atZero : inst2 Z i x' = (zero : PTm (k+1)) := by simp only [Z, inst2, ConciseIPRA.PTm.subst_zero]
    rw [atZero, first_part_at, involution_mapped_at, second_part_at]
    exact (rem_zero q').eqTrans splitZero.eqSymm
  have hZero : Γ ⊢[PRAAx] ap2 (sumF Z) N x ≐ zero := by
    refine sum_zero_of_bounded Z x N (.allI (.impI ?_))
    simpa only [Z, inst2, ConciseIPRA.PTm.subst_zero] using
      (Prf.eqRefl (Γ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) zero)
  exact split.eqTrans (reindexed.eqTrans (endSum.eqSymm.eqTrans
    ((congrAp2 remF hZero (.eqRefl q)).eqTrans (rem_zero q))))

/-- If two streams cancel after pairing their live indices by the
involution, the residues of the two original sums add to zero. -/
theorem rem_sum_add_zero_of_involution (f g p : PTm 2) (q N x : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (inv : Γ ⊢[PRAAx] boundedInvolution p N x)
    (pairZero : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      rem (inst2 f (var 0) (Syn.shift x) + inst2 g (inst2 p (var 0) (Syn.shift x)) (Syn.shift x))
        (Syn.shift q) ≐ zero)) :
    Γ ⊢[PRAAx] rem (ap2 (sumF f) N x + ap2 (sumF g) N x) q ≐ zero := by
  let Z : PTm 2 := zero
  let J := involutionMappedBody g p
  have reindexed := congrAp2 remF (congrAdd (.eqRefl (ap2 (sumF f) N x))
    (sum_reindex_involution g p N x inv).eqSymm) (.eqRefl q)
  have cancels : Γ ⊢[PRAAx] rem (ap2 (sumF Z) N x) q ≐
      rem (ap2 (sumF f) N x + ap2 (sumF J) N x) q := by
    refine rem_sum_add Z f J q N x x x hq (.allI (.impI ?_))
    let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
    have live : Δ ⊢[PRAAx] lt (var 0) (Syn.shift N) := Prf.hyp0
    change Δ ⊢[PRAAx] rem (inst2 Z (var 0) (Syn.shift x)) (Syn.shift q) ≐
      rem (inst2 f (var 0) (Syn.shift x) + inst2 (involutionMappedBody g p) (var 0) (Syn.shift x)) (Syn.shift q)
    have hZero : inst2 Z (var 0) (Syn.shift x) = zero := by
      simp only [Z, inst2, ConciseIPRA.PTm.subst_zero]
    rw [hZero, involution_mapped_at]
    exact (rem_zero (Syn.shift q)).eqTrans (pairZero.allOpen.wk.impE live).eqSymm
  have hZero : Γ ⊢[PRAAx] ap2 (sumF Z) N x ≐ zero := by
    refine sum_zero_of_bounded Z x N (.allI (.impI ?_))
    simpa only [Z, inst2, ConciseIPRA.PTm.subst_zero] using
      (Prf.eqRefl (Γ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) zero)
  exact reindexed.eqTrans (cancels.eqSymm.eqTrans ((congrAp2 remF hZero (.eqRefl q)).eqTrans (rem_zero q)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthFiniteInvolution
