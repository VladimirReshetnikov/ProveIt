import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Bordering.TerminalBorderingColumns

/-!
# Bounded height profiles as fixed-radix words

A profile of `N` columns and height horizon `L` uses exactly `N` digits
in radix `L + 1`. The recurrence can index its memoized child family
directly by the height word.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceHeightWords

open_ipra exports
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Foundations
open MasterCertificate (entry entry_congr sequence sequence_length sequence_decode subst_entry subst_sequence)
open SequenceComposition (length sequence_congr_bounded)
open RuntimePermutationWords (digit digitBody data radixBody vectorBody vector_at radix_at places
  subst_data digit_body_at suffix_balance)

open scoped Fm

set_option autoImplicit false
set_option maxHeartbeats 230000

variable {n : ℕ} {Γ : List (Fm PTm n)}

def heightRadix (L : PTm n) : PTm n := succ L

def heightSpace (L N : PTm n) : PTm n := pw (heightRadix L) N

def heightWord (L N H : PTm n) : PTm n :=
  MixedRadix.Cd radixBody vectorBody N (data (heightRadix L) H)

def decodedHeights (L N c : PTm n) : PTm n :=
  sequence digitBody N (data (heightRadix L) c)

/-- Every digit read from the original height sequence fits the radix. -/
def boundedHeights (L N H : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶ lt (entry (Syn.shift H) (var 0)) (heightRadix (Syn.shift L)))

ipra_subst heightRadix [ConciseIPRA.PTm.subst_succ]
ipra_subst heightSpace
ipra_subst heightWord [subst_data, subst_ap2]
ipra_subst decodedHeights [subst_sequence, subst_data]
ipra_subst boundedHeights [Syn.subst_shift, Syn.shift_subst, subst_entry]

theorem bounded_height_at (L N H i : PTm n) (h : Γ ⊢[PRAAx] boundedHeights L N H)
    (hi : Γ ⊢[PRAAx] lt i N) : Γ ⊢[PRAAx] lt (entry H i) (heightRadix L) := by
  unfold boundedHeights at h
  exact .impE (by ipra_simpa_inst [Fm.subst_imp, subst_lt, subst_entry, subst_heightRadix] using h.allE i) hi

theorem decoded_height_length (L N c : PTm n) :
    Γ ⊢[PRAAx] length (decodedHeights L N c) ≐ N :=
  sequence_length _ _ _

theorem decoded_height_at (L N c i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (decodedHeights L N c) i ≐ digit (heightRadix L) c i :=
  (sequence_decode digitBody hi).eqTrans (digit_body_at _ _ _)

theorem decoded_heights_bounded (L N c : PTm n) :
    Γ ⊢[PRAAx] boundedHeights L N (decodedHeights L N c) := by
  refine .allI (.impI ?_)
  have h := decoded_height_at (Γ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) (Syn.shift L) (Syn.shift N) (Syn.shift c) (var 0) Prf.hyp0
  have bound : (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx] lt (digit (heightRadix (Syn.shift L)) (Syn.shift c) (var 0))
      (heightRadix (Syn.shift L)) :=
    (div_mod (quo (Syn.shift c) (pw (heightRadix (Syn.shift L)) (var 0))) (Syn.shift L)).andE₂
  simpa only [Syn.shift, subst_decodedHeights, subst_heightRadix] using
    lt_congr h.eqSymm (.eqRefl _) bound

private theorem digit_bounds (L N H : PTm n) (h : Γ ⊢[PRAAx] boundedHeights L N H) :
    Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      lt (inst2 vectorBody (var 0) (Syn.shift (data (heightRadix L) H)))
        (inst2 radixBody (var 0) (Syn.shift (data (heightRadix L) H)))) := by
  refine .allI (.impI ?_)
  have hs : Γ.map Fm.shift ⊢[PRAAx] boundedHeights (Syn.shift L) (Syn.shift N) (Syn.shift H) := by
    simpa only [Fm.shift, Syn.shift, subst_boundedHeights] using h.shift
  simpa only [Syn.shift, subst_data, subst_heightRadix] using
    lt_congr (vector_at _ _ _).eqSymm (radix_at _ _ _).eqSymm
      (bounded_height_at _ _ _ _ hs.wk Prf.hyp0)

theorem height_word_bound (L N H : PTm n) (h : Γ ⊢[PRAAx] boundedHeights L N H) :
    Γ ⊢[PRAAx] lt (heightWord L N H) (heightSpace L N) :=
  lt_congr (.eqRefl _) (places _ _ _) (MixedRadix.code_lt _ _ _ _ (digit_bounds L N H h))

/-- Packing a bounded height profile preserves every live column height. -/
theorem height_decode_pack (L N H i : PTm n) (h : Γ ⊢[PRAAx] boundedHeights L N H)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (decodedHeights L N (heightWord L N H)) i ≐ entry H i := by
  let t := monus N (succ i)
  let x := data (heightRadix L) H
  have span := suffix_balance N i hi
  have all : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (succ i + t)) ⟶
      lt (inst2 vectorBody (var 0) (Syn.shift x)) (inst2 radixBody (var 0) (Syn.shift x))) := by
    refine .allI (.impI ?_)
    have hs : Γ.map Fm.shift ⊢[PRAAx] Syn.shift (succ i + t) ≐ Syn.shift N := span.shift
    exact .impE (digit_bounds L N H h).allOpen.wk (lt_congr (.eqRefl _) hs.wk Prf.hyp0)
  have same : Γ ⊢[PRAAx] MixedRadix.Cd radixBody vectorBody (succ i + t) x ≐ heightWord L N H :=
    congrAp2 (sumF (MixedRadix.dP radixBody vectorBody)) span (.eqRefl _)
  refine (decoded_height_at L N _ i hi).eqTrans ?_
  exact (congrAp2 remF (congrAp2 quoF same (places _ _ _)) (radix_at _ _ _)).eqSymm.eqTrans
    ((MixedRadix.decode all).eqTrans (vector_at _ _ _))

/-- Decoding a packed canonical sequence recovers its entire sequence code. -/
theorem height_decode_canonical (L N H : PTm n) (h : Γ ⊢[PRAAx] boundedHeights L N H)
    (canonical : ∃ F : PTm 2, ∃ x : PTm n, Γ ⊢[PRAAx] H ≐ sequence F N x) :
    Γ ⊢[PRAAx] decodedHeights L N (heightWord L N H) ≐ H := by
  obtain ⟨F, x, q⟩ := canonical
  refine (show Γ ⊢[PRAAx] decodedHeights L N (heightWord L N H) ≐ sequence F N x from ?_).eqTrans q.eqSymm
  unfold decodedHeights
  apply sequence_congr_bounded
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
  have hs : Γ.map Fm.shift ⊢[PRAAx] boundedHeights (Syn.shift L) (Syn.shift N) (Syn.shift H) := by
    simpa only [Fm.shift, Syn.shift, subst_boundedHeights] using h.shift
  have qs : Γ.map Fm.shift ⊢[PRAAx] Syn.shift H ≐ sequence F (Syn.shift N) (Syn.shift x) := by
    simpa only [Fm.shift, Fm.subst_eq, Syn.shift, subst_sequence] using q.shift
  have read := height_decode_pack (Γ := Δ) (Syn.shift L) (Syn.shift N) (Syn.shift H)
    (var 0) hs.wk Prf.hyp0
  have left : Δ ⊢[PRAAx]
      entry (decodedHeights (Syn.shift L) (Syn.shift N)
        (heightWord (Syn.shift L) (Syn.shift N) (Syn.shift H))) (var 0) ≐
      inst2 digitBody (var 0) (data (heightRadix (Syn.shift L))
        (heightWord (Syn.shift L) (Syn.shift N) (Syn.shift H))) :=
    sequence_decode digitBody Prf.hyp0
  have right := sequence_decode (Γ := Δ) F (x := Syn.shift x) Prf.hyp0
  simpa only [Δ, Syn.shift, subst_data, subst_heightRadix, subst_heightWord] using
    left.eqSymm.eqTrans (read.eqTrans ((entry_congr qs.wk (.eqRefl _)).eqTrans right))

/-- Repacking a valid height ordinal returns that exact ordinal. -/
theorem height_pack_decode (L N c : PTm n) (hc : Γ ⊢[PRAAx] lt c (heightSpace L N)) :
    Γ ⊢[PRAAx] heightWord L N (decodedHeights L N c) ≐ c := by
  let B := heightRadix L
  have words : Γ ⊢[PRAAx] heightWord L N (decodedHeights L N c) ≐
      MixedRadix.Cd radixBody (MixedRadixExpansion.dgB radixBody) N (data B c) := by
    apply sum_congr_bounded
    refine .allI (.impI ?_)
    simp only [Syn.shift, subst_data, subst_decodedHeights, subst_heightRadix, MixedRadix.inst2_dP]
    exact congrMul
      ((vector_at _ _ _).eqTrans ((decoded_height_at _ _ _ _ Prf.hyp0).eqTrans
        (RuntimePermutationWords.decoded_digit _ _ _).eqSymm))
      ((places _ _ _).eqTrans (places _ _ _).eqSymm)
  have positive : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      lt zero (inst2 radixBody (var 0) (Syn.shift (data B c)))) := by
    refine .allI (.impI ?_)
    simp only [Syn.shift, subst_data]
    exact lt_congr (.eqRefl _) (radix_at _ _ _).eqSymm (zero_lt_succ _)
  have range : Γ ⊢[PRAAx] lt (fstT (data B c)) (MixedRadix.Pl radixBody N (data B c)) :=
    lt_congr (fst_pair _ _).eqSymm (places _ _ _).eqSymm hc
  exact words.eqTrans ((MixedRadixExpansion.reencode positive range).eqTrans (fst_pair _ _))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceHeightWords
