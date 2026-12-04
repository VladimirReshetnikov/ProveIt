import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterCoverage
import IPRADerivations.Foundations.FilteredEnumerationCode

/-!
# An actual bounded producer of exact exponent-table packets

Each modulus has a bounded list of raw radix codes. The rank/select
backend retains precisely the numeric character codes. The resulting
indices are mapped to the packed tables accepted by the report checker.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.GeneratedExponentTables

open_ipra
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.Foundations.BoundedSyntax (bit_cases bit_subst bounded_reflection formula formula_subst)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode sequence_length subst_entry subst_sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open DirichletCharacter
open NonprincipalExponentCoefficient (TableMatches)
open RawExponentTableProgram (rawTable rawBound totientT read_totientT subst_rawTable subst_rawBound subst_totientT)
open RawCharacterVerifier (digits validityBit validitySyntax validitySyntax_subst read_validityBit)
open CharacterExponentValidity (Valid)
open RawCharacterCoverage (exists_accepted_rawTable matches_iff_digit_value validityBit_iff_exists_matching)
open StandardArithmetic (eval_inst2 eval_eq_single holds_lt)
open StandardGaussianFiniteFolds (eval_numeral)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def keep : PTm 2 := validityBit (var 0) (var 1) (totientT (var 1))

private def limit (q : PTm n) : PTm n := rawBound q (totientT q)

private def labels (q : PTm n) : PTm n := FilteredEnumerationCode.list keep (limit q) q

/-- The number of retained nonprincipal character codes at the given modulus. -/
def count (q : PTm n) : PTm n := FilteredEnumerationCode.count keep (limit q) q

/-- A raw code at the corresponding position in the ordered retained list. -/
def rawAt (q i : PTm n) : PTm n := entry (labels q) i

private def packet (q raw : PTm n) : PTm n := pairT (totientT q) (rawTable raw q (totientT q))

private def packetBody : PTm 2 :=
  packet (fstT (var 1)) (entry (sndT (var 1)) (var 0))

/-- The packed nonprincipal exponent tables at a single modulus. -/
def block (q : PTm n) : PTm n := sequence packetBody (count q) (pairT q (labels q))

/-- Produce every packet block through the given upper modulus, independently
of the modulus whose divisors the report checker will scan. -/
def tables (U : PTm n) : PTm n := sequence (block (var 0)) (succ U) zero

ipra_subst limit
ipra_subst labels [FilteredEnumerationCode.subst_list]
ipra_subst count [FilteredEnumerationCode.subst_count]
ipra_subst rawAt
ipra_subst packet
ipra_subst block
ipra_subst tables

theorem labels_length (q : PTm n) : Γ ⊢[PRAAx] length (labels q) ≐ count q :=
  FilteredEnumerationCode.list_length _ _ _

private theorem packetBody_at (q i : PTm n) :
    Γ ⊢[PRAAx] inst2 packetBody i (pairT q (labels q)) ≐ packet q (rawAt q i) := by
  simp only [packetBody,inst2,subst_packet,subst_fstT,subst_sndT,subst_entry,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  unfold rawAt
  ipra_congr (packet (var 0) (var 1) : PTm 2)
    with [fst_pair _ _,entry_congr (snd_pair _ _) (.eqRefl _)]

/-- The packet at a live index uses the corresponding retained raw code. -/
theorem block_entry (q i : PTm n) (hi : Γ ⊢[PRAAx] lt i (count q)) :
    Γ ⊢[PRAAx] entry (block q) i ≐ packet q (rawAt q i) :=
  (sequence_decode packetBody hi).eqTrans (packetBody_at q i)

theorem tables_block (U q : PTm n) (hq : Γ ⊢[PRAAx] lt q (succ U)) :
    Γ ⊢[PRAAx] entry (tables U) q ≐ block q := by
  have hb := sequence_decode (block (var 0)) (x := (zero : PTm n)) hq
  simpa only [tables,inst2,subst_block,Syn.subst_var,Matrix.cons_val_zero] using hb

theorem tables_block_length (U q : PTm n) (hq : Γ ⊢[PRAAx] lt q (succ U)) :
    Γ ⊢[PRAAx] length (entry (tables U) q) ≐ count q :=
  (congrFst (tables_block U q hq)).eqTrans (sequence_length _ _ _)

theorem tables_packet (U q i : PTm n) (hq : Γ ⊢[PRAAx] lt q (succ U))
    (hi : Γ ⊢[PRAAx] lt i (count q)) :
    Γ ⊢[PRAAx] entry (entry (tables U) q) i ≐ pairT (totientT q) (rawTable (rawAt q i) q (totientT q)) :=
  (entry_congr (tables_block U q hq) (.eqRefl _)).eqTrans (block_entry q i hi)

private theorem read_keep (raw q : PTm n) (e : Fin n → ℕ) (hq : 0 < termValue q e) :
    termValue (inst2 keep raw q) e ≠ 0 ↔
      Valid (termValue q e) (termValue (totientT q) e)
        (digits (termValue raw e) (termValue (totientT q) e)) := by
  rw [eval_inst2]
  let v : Fin 2 → ℕ := ![termValue raw e,termValue q e]
  have hqt : 0 < termValue (var 1 : PTm 2) v := hq
  have htot : termValue (totientT (var 1 : PTm 2)) v = termValue (totientT q) e :=
    (read_totientT _ _ hqt).trans (read_totientT _ _ hq).symm
  have hh : 0 < termValue (totientT (var 1 : PTm 2)) v := by
    rw [read_totientT _ _ hqt]
    exact Nat.totient_pos.2 hqt
  have hb := read_validityBit (var 0 : PTm 2) (var 1) (totientT (var 1)) v hqt hh
  have hCases : termValue keep v = 0 ∨ termValue keep v = 1 :=
    naturalTerms_sound (bit_cases (Γ := []) (validitySyntax (var 0 : PTm 2) (var 1) (totientT (var 1))) var)
      v (by simp)
  have hNZ : termValue keep v ≠ 0 ↔ termValue keep v = 1 := by
    rcases hCases with h | h <;> simp [h]
  rw [hNZ]
  change termValue keep v = 1 ↔ _
  rw [← htot]
  exact hb

/-- The retention test used by the actual ordered list. -/
def retention (q raw : PTm n) : PTm n := inst2 keep raw q

/-- The actual retention test reflects the four arithmetic character rules. -/
theorem retention_reflects (q raw : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (neg (retention q raw ≐ zero))
      (formula (validitySyntax raw q (totientT q))) := by
  let S := validitySyntax (var 0 : PTm 2) (var 1) (totientT (var 1))
  let σ : Fin 2 → PTm n := ![raw,q]
  have he : S.subst σ = validitySyntax raw q (totientT q) := by
    simp only [S,σ,validitySyntax_subst,subst_totientT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have hr : Γ ⊢[PRAAx] Fm.iff (retention q raw ≐ one) (formula (validitySyntax raw q (totientT q))) := by
    have hb := bounded_reflection (Γ := Γ) S σ
    rw [← formula_subst,he] at hb
    simpa only [retention,keep,inst2,validityBit,S,σ,bit_subst,Syn.subst_var] using hb
  have hc : Γ ⊢[PRAAx] (retention q raw ≐ zero) ⋎ (retention q raw ≐ one) := by
    simpa only [retention,keep,inst2,validityBit,S,σ,bit_subst,Syn.subst_var] using bit_cases (Γ := Γ) S σ
  refine .iffI (.impI ?_) (.impI (.impI ?_))
  · refine .orE hc.wk ?_ (.iffMp hr.wk.wk Prf.hyp0)
    exact .botE _ (.impE Prf.hyp1 Prf.hyp0)
  · exact BoundedReflection.one_ne_zero _ ((Prf.iffMpr hr.wk.wk Prf.hyp1).eqSymm.eqTrans Prf.hyp0)

/-- Every live source packet satisfies the same literal character tests used by retention. -/
theorem retained_validity (q i : PTm n) (hi : Γ ⊢[PRAAx] lt i (count q)) :
    Γ ⊢[PRAAx] formula (validitySyntax (rawAt q i) q (totientT q)) :=
  .iffMp (retention_reflects q (rawAt q i)) (FilteredEnumerationCode.entry_valid keep (limit q) q i hi)

/-- The insertion rank of the raw code in the actual ordered list. -/
def indexOfRaw (q raw : PTm n) : PTm n := rank keep raw q

/-- A live entry of the retained list is below the raw-vector bound. -/
theorem rawAt_bound (q i : PTm n) (hi : Γ ⊢[PRAAx] lt i (count q)) :
    Γ ⊢[PRAAx] lt (rawAt q i) (rawBound q (totientT q)) :=
  FilteredEnumerationCode.entry_bound keep (limit q) q i hi

/-- Ranking the raw code at a live list position recovers that position. -/
theorem indexOfRaw_rawAt (q i : PTm n) (hi : Γ ⊢[PRAAx] lt i (count q)) :
    Γ ⊢[PRAAx] indexOfRaw q (rawAt q i) ≐ i := by
  let r := FilteredEnumeration.sel keep i (limit q) q
  have read : Γ ⊢[PRAAx] rawAt q i ≐ r :=
    FilteredEnumerationCode.list_lookup keep (limit q) q i hi
  have rankEq : Γ ⊢[PRAAx] indexOfRaw q (rawAt q i) ≐ indexOfRaw q r := by
    ipra_congr (indexOfRaw (var 0) (var 1) : PTm 2) with [.eqRefl q,read]
      using [indexOfRaw,rank,subst_ap2]
  exact rankEq.eqTrans (FilteredEnumeration.sel_spec keep hi).andE₂.andE₂

/-- A bounded retained raw code is stored at its computed rank. -/
theorem indexOfRaw_lookup (q raw : PTm n) (hb : Γ ⊢[PRAAx] lt raw (rawBound q (totientT q)))
    (hk : Γ ⊢[PRAAx] neg (retention q raw ≐ zero)) :
    Γ ⊢[PRAAx] lt (indexOfRaw q raw) (count q) ⋏ rawAt q (indexOfRaw q raw) ≐ raw :=
  FilteredEnumerationCode.listed keep (limit q) q raw hb hk

/-- At a positive modulus the retained bit reads back the exact character rule. -/
theorem read_retention (q raw : PTm n) (e : Fin n → ℕ) (hq : 0 < termValue q e) :
    termValue (retention q raw) e ≠ 0 ↔
      Valid (termValue q e) (termValue (totientT q) e)
        (digits (termValue raw e) (termValue (totientT q) e)) :=
  read_keep raw q e hq

/-- Checked readback of the actual rank and the stored raw code at that rank. -/
theorem read_indexOfRaw_lookup (q raw : PTm n) (e : Fin n → ℕ)
    (hb : termValue raw e < termValue (rawBound q (totientT q)) e)
    (hk : termValue (retention q raw) e ≠ 0) :
    termValue (indexOfRaw q raw) e < termValue (count q) e ∧
      termValue (rawAt q (indexOfRaw q raw)) e = termValue raw e := by
  let bound := lt raw (rawBound q (totientT q))
  let kept := neg (retention q raw ≐ zero)
  have hbound : naturalTerms.Holds bound e := (holds_lt _ _ e).2 hb
  have hkept : naturalTerms.Holds kept e := hk
  have H := naturalTerms_sound (indexOfRaw_lookup (Γ := [kept,bound]) q raw Prf.hyp1 Prf.hyp0)
    e (by simp [hbound,hkept])
  exact ⟨(holds_lt _ _ e).1 H.1,H.2⟩

/-- Each live index returned by the finite program is a valid character code. -/
theorem read_rawAt_valid (q i : PTm n) (e : Fin n → ℕ) (hq : 0 < termValue q e)
    (hi : termValue i e < termValue (count q) e) :
    Valid (termValue q e) (termValue (totientT q) e)
      (digits (termValue (rawAt q i) e) (termValue (totientT q) e)) := by
  have hhi := (holds_lt i (count q) e).2 hi
  have pr : [lt i (count q)] ⊢[PRAAx] neg (inst2 keep (rawAt q i) q ≐ zero) :=
    FilteredEnumerationCode.entry_valid keep (limit q) q i Prf.hyp0
  exact (read_keep _ _ e hq).1 (naturalTerms_sound pr e (by simpa using hhi))

/-- Read an indexed raw code using any term representing the same index. -/
theorem read_index_congr (q i i' : PTm n) (e : Fin n → ℕ)
    (h : termValue i e = termValue i' e) : termValue (rawAt q i) e = termValue (rawAt q i') e :=
  eval_eq_single (A := i ≐ i') e h (entry_congr (.eqRefl _) Prf.hyp0)

/-- The retained list contains a packed table for every actual nonprincipal character. -/
theorem exists_retained_matching (q : PTm n) (e : Fin n → ℕ) [NeZero (termValue q e)]
    (χ : DirichletCharacter ℂ (termValue q e)) (hχ : χ ≠ 1) :
    ∃ i < termValue (count q) e,
      TableMatches (rawTable (rawAt q (num i)) q (totientT q)) q (totientT q) e χ := by
  let h := totientT q
  have hq := NeZero.pos (termValue q e)
  have hh : 0 < termValue h e := by rw [read_totientT _ _ hq]; exact Nat.totient_pos.2 hq
  obtain ⟨r,hr,hrbit,hrmatches⟩ := exists_accepted_rawTable q e χ hχ
  let rT : PTm n := num r
  let iT := rank keep rT q
  let i := termValue iT e
  have hlt : naturalTerms.Holds (lt rT (limit q)) e :=
    (holds_lt _ _ e).2 (by simpa only [rT,limit,eval_numeral] using hr)
  have hv := (read_validityBit rT q h e hq hh).1 hrbit
  have hK : naturalTerms.Holds (neg (inst2 keep rT q ≐ zero)) e := (read_keep rT q e hq).2 hv
  have pr : [neg (inst2 keep rT q ≐ zero),lt rT (limit q)] ⊢[PRAAx]
      lt iT (count q) ⋏ entry (labels q) iT ≐ rT :=
    FilteredEnumerationCode.listed keep (limit q) q rT Prf.hyp1 Prf.hyp0
  have hp := naturalTerms_sound pr e (by simp [hK,hlt])
  have hi : i < termValue (count q) e := (holds_lt _ _ e).1 hp.1
  have hentry : termValue (rawAt q (num i)) e = termValue rT e :=
    (read_index_congr q (num i) iT e (eval_numeral _ _)).trans hp.2
  refine ⟨i,hi,(matches_iff_digit_value _ _ _ _ _).2 ?_⟩
  intro a ha
  rw [hentry]
  exact (matches_iff_digit_value _ _ _ _ _).1 hrmatches a ha

/-- Read the order and exponent-table fields of a produced packet. -/
theorem read_packet_fields (U q i : PTm n) (e : Fin n → ℕ)
    (hq : termValue q e < termValue (succ U) e) (hi : termValue i e < termValue (count q) e) :
    let p := entry (entry (tables U) q) i
    termValue (fstT p) e = termValue (totientT q) e ∧
      termValue (sndT p) e = termValue (rawTable (rawAt q i) q (totientT q)) e := by
  let p := entry (entry (tables U) q) i
  have hq' := (holds_lt q (succ U) e).2 hq
  have hi' := (holds_lt i (count q) e).2 hi
  have pr : [lt i (count q),lt q (succ U)] ⊢[PRAAx]
      fstT p ≐ totientT q ⋏ sndT p ≐ rawTable (rawAt q i) q (totientT q) := by
    have h := tables_packet (Γ := [lt i (count q),lt q (succ U)]) U q i Prf.hyp1 Prf.hyp0
    exact .andI ((congrFst h).eqTrans (fst_pair _ _)) ((congrSnd h).eqTrans (snd_pair _ _))
  exact naturalTerms_sound pr e (by simp [hq',hi'])

/-- The number of live packets in a produced block at the given valuation. -/
theorem read_block_length (U q : PTm n) (e : Fin n → ℕ)
    (hq : termValue q e < termValue (succ U) e) :
    termValue (length (entry (tables U) q)) e = termValue (count q) e :=
  eval_eq_single e ((holds_lt q (succ U) e).2 hq) (tables_block_length U q Prf.hyp0)

/-- Changing an exponent code and order to equal natural values preserves its interpretation. -/
theorem matches_congr (C C' h h' q : PTm n) (e : Fin n → ℕ)
    (χ : DirichletCharacter ℂ (termValue q e)) (hC : termValue C e = termValue C' e)
    (hh : termValue h e = termValue h' e) (hm : TableMatches C' q h' e χ) :
    TableMatches C q h e χ := by
  intro i hi
  have he : termValue (entry C (num i)) e = termValue (entry C' (num i)) e :=
    eval_eq_single (A := C ≐ C') e hC (entry_congr Prf.hyp0 (.eqRefl _))
  change (termValue (entry C (num i)) e = 0 ∧ _) ∨ _
  rw [he,hh]
  exact hm i hi

/-- Every live packet in a positive-modulus block matches some nonprincipal character. -/
theorem produced_packet_matches (U q i : PTm n) (e : Fin n → ℕ)
    [NeZero (termValue q e)]
    (hU : termValue q e < termValue (succ U) e)
    (hi : termValue i e < termValue (length (entry (tables U) q)) e) :
    let p := entry (entry (tables U) q) i
    0 < termValue (fstT p) e ∧ ∃ χ : DirichletCharacter ℂ (termValue q e),
      χ ≠ 1 ∧ TableMatches (sndT p) q (fstT p) e χ := by
  let h := totientT q
  let r := rawAt q i
  have hq := NeZero.pos (termValue q e)
  have hh : 0 < termValue h e := by rw [read_totientT _ _ hq]; exact Nat.totient_pos.2 hq
  have hi' := hi
  rw [read_block_length U q e hU] at hi'
  have hv := read_rawAt_valid q i e hq hi'
  have hp := read_packet_fields U q i e hU hi'
  obtain ⟨χ,hχ,hm⟩ := (validityBit_iff_exists_matching r q h e hh).1
    ((read_validityBit r q h e hq hh).2 hv)
  exact ⟨hp.1.symm ▸ hh,χ,hχ,matches_congr _ _ _ _ _ e χ hp.2 hp.1 hm⟩

/-- Every nonprincipal character of an included modulus has a matching
packet in the actual produced block. -/
theorem exists_produced_matching (U q : PTm n) (e : Fin n → ℕ)
    [NeZero (termValue q e)] (χ : DirichletCharacter ℂ (termValue q e)) (hχ : χ ≠ 1)
    (hU : termValue q e < termValue (succ U) e) :
    ∃ i < termValue (length (entry (tables U) q)) e,
      let p := entry (entry (tables U) q) (num i)
      TableMatches (sndT p) q (fstT p) e χ := by
  obtain ⟨i,hi,hm⟩ := exists_retained_matching q e χ hχ
  have hc : termValue (num i : PTm n) e < termValue (count q) e := by
    rwa [eval_numeral]
  have hp := read_packet_fields U q (num i) e hU hc
  refine ⟨i,by rwa [read_block_length U q e hU],?_⟩
  exact matches_congr _ _ _ _ _ e χ hp.2 hp.1 hm

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.GeneratedExponentTables
