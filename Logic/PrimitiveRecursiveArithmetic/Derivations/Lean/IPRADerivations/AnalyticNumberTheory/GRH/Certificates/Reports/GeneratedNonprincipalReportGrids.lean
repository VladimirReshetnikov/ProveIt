import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.GeneratedExponentTables
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Bounds.NonprincipalReportGridAcceptance

/-!
# The generated nonprincipal report certificate family

The same supplied-packet verifier now receives the literal packet array
from the primitive-recursive character producer. The divisor modulus and
the modulus cutoff are independent object inputs.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.GeneratedNonprincipalReportGrids

open_ipra
open LeanProofs.IPRA.Foundations.BoundedSyntax (formula)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms)
open DirichletCharacter
open NonprincipalExponentCoefficient (TableMatches)
open OneSidedReportScale (reportL reportJ)
open OneSidedReportScaleTerms (reportLT reportJT read_reportLT read_reportJT)
open CountedGridResolutionTerm (resolutionT read_resolutionT)
open WiderBoxCountedMargin (resolution_pos)
open WiderBoxMargin (InWiderBox)
open StandardArithmetic (eval_add eval_mul eval_two eval_succ eval_shift)
open StandardGaussianFiniteFolds (eval_numeral)
open NonprincipalReportGridAcceptance (nonprincipalAt read_nonprincipalAt familyBitUpTo familySyntaxUpTo
  family_verify_upTo read_familyBitUpTo packetAt packetSyntax holds_packetSyntax)
open GeneratedExponentTables (tables subst_tables produced_packet_matches read_block_length
  rawAt subst_rawAt read_index_congr count read_packet_fields matches_congr exists_retained_matching)
open RawExponentTableProgram (rawTable totientT read_totientT)
open RawCharacterCoverage (matches_iff_digit_value)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Run the supplied-packet checker on the generated array up to U. -/
def generatedBitUpTo (m U N : PTm n) : PTm n := familyBitUpTo (tables U) m U N

/-- Run the same verifier on every divisor of m. -/
def generatedBit (m N : PTm n) : PTm n := generatedBitUpTo m m N

/-- The generated scan uses exactly the existing supplied-packet specification in iPRA. -/
theorem generated_verify_upTo (m U N : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (generatedBitUpTo m U N ≐ one) (formula (familySyntaxUpTo (tables U) m U N)) :=
  family_verify_upTo _ _ _ _

/-- Given a matching exponent table, the analytic wider-box premise pays
the actual computed-resolution nonprincipal grid at either cutoff. -/
theorem nonprincipalAt_accepts_of_wider_zero_free (C q h N y : PTm n) (e : Fin n → ℕ)
    [NeZero (termValue q e)] (χ : DirichletCharacter ℂ (termValue q e)) (hχ : χ ≠ 1)
    (hh : 0 < termValue h e) (hC : TableMatches C q h e χ)
    (hnz : ∀ z, InWiderBox (reportL (termValue N e)) (reportJ (termValue q e) (termValue y e)+8) z →
      χ.LFunction z ≠ 0) : termValue (nonprincipalAt C q h N y) e = 1 := by
  let J := reportJT q y
  let L := reportLT N
  let H := J+num 8
  let D := resolutionT q L H
  have hq := NeZero.pos (termValue q e)
  have hL' : termValue L e = reportL (termValue N e) := read_reportLT N e
  have hJ' : termValue J e = reportJ (termValue q e) (termValue y e) := read_reportJT q y e
  have hH : termValue H e = termValue J e+8 := by simp only [H,eval_add,eval_numeral]
  have hL : 0 < termValue L e := by rw [hL']; exact Nat.succ_pos _
  have hD : 0 < termValue D e := by rw [show termValue D e = _ from read_resolutionT q L H e]; exact resolution_pos _ _ _
  have hg := WiderBoxCountedGridPrecision.nonprincipal_holds_gridFormula_at_resolution
    C q h J L H D e χ hχ hh hC hL hH.le (read_resolutionT q L H e)
    (by simpa only [hL',hH,hJ'] using hnz)
  exact (read_nonprincipalAt C q h N y e hq).2
    ((NonprincipalExponentGridFormula.holds_gridFormula_iff C q h J L H D e hq hL hD).1 hg)

private theorem twice_shifted_tables (U : PTm n) :
    Syn.shift (Syn.shift (tables U)) = tables (Syn.shift (Syn.shift U)) := by
  simp only [Syn.shift,subst_tables]

private theorem shifted_block_length (T : PTm n) :
    Syn.shift (length (entry (Syn.shift T) (var 0))) =
      length (entry (Syn.shift (Syn.shift T)) (var 1)) := by
  simp only [length,Syn.shift,subst_fstT,subst_entry,Syn.subst_var,Fin.succ_zero_eq_one]

/-- The analytic premises for the nonprincipal characters scanned up to U. -/
def WiderZeroFreeUpTo (m U N : ℕ) : Prop :=
  ∀ q, ∀ hq : q ∈ m.divisors, q ≤ U →
    letI : NeZero q := ⟨(Nat.pos_of_mem_divisors hq).ne'⟩
    ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ∀ y, y = N ∨ y = 2*N →
        ∀ z, InWiderBox (reportL N) (reportJ q y+8) z → χ.LFunction z ≠ 0

/-- Wider-box exclusion for the scanned nonprincipal characters suffices for
acceptance of the literal generated family at any natural assignment. -/
theorem generated_accepts_of_wider_zero_free (m U N : PTm n) (e : Fin n → ℕ)
    (hm : 0 < termValue m e)
    (hnz : WiderZeroFreeUpTo (termValue m e) (termValue U e) (termValue N e)) :
    termValue (generatedBitUpTo m U N) e = 1 := by
  apply (read_familyBitUpTo (tables U) m U N e hm).2
  intro q hq hqU i hi
  let up := fun t : PTm n => Syn.shift (Syn.shift t)
  let v : Fin (n+2) → ℕ := Fin.cases i (Fin.cases q e)
  let qT : PTm (n+2) := var 1
  let iT : PTm (n+2) := var 0
  let p := packetAt (up (tables U)) qT iT
  let C := sndT p
  let h := fstT p
  have hq' := Nat.pos_of_mem_divisors hq
  letI : NeZero q := ⟨hq'.ne'⟩
  letI : NeZero (termValue qT v) := ⟨hq'.ne'⟩
  have hqT : termValue qT v = q := rfl
  have hiT : termValue iT v = i := rfl
  have hvU : termValue qT v < termValue (succ (up U)) v := by
    rw [eval_succ,show termValue (up U) v = termValue U e by simp only [up,v,eval_shift]]
    exact Nat.lt_succ_of_le hqU
  have hvi : termValue iT v < termValue (length (entry (tables (up U)) qT)) v := by
    rw [hiT,← twice_shifted_tables U,← shifted_block_length (tables U)]
    simpa only [v,eval_shift] using hi
  have hpacket : p = entry (entry (tables (up U)) qT) iT := by
    unfold p packetAt up
    rw [twice_shifted_tables]
  have hvalid := produced_packet_matches (up U) qT iT v hvU hvi
  have hp : 0 < termValue h v ∧ ∃ χ : DirichletCharacter ℂ (termValue qT v),
      χ ≠ 1 ∧ TableMatches C qT h v χ := by
    simpa only [C,h,hpacket] using hvalid
  obtain ⟨hh,χ,hχ,hC⟩ := hp
  have hn' : termValue (up N) v = termValue N e := by simp only [up,v,eval_shift]
  have hn'' : termValue (two*up N) v = 2*termValue N e := by rw [eval_mul,eval_two,hn']
  have h₁ := hnz q hq hqU χ hχ (termValue N e) (Or.inl rfl)
  have h₂ := hnz q hq hqU χ hχ (2*termValue N e) (Or.inr rfl)
  change naturalTerms.Holds (formula (packetSyntax (up (tables U)) qT iT (up N))) v
  apply (holds_packetSyntax (up (tables U)) qT iT (up N) v).2
  refine ⟨hh,nonprincipalAt_accepts_of_wider_zero_free C qT h (up N) (up N) v χ hχ hh hC ?_,
    nonprincipalAt_accepts_of_wider_zero_free C qT h (up N) (two*up N) v χ hχ hh hC ?_⟩
  · intro z hz
    exact h₁ z (by simpa only [hqT,hn'] using hz)
  · intro z hz
    exact h₂ z (by simpa only [hqT,hn',hn''] using hz)

/-- Acceptance supplies a matching packet with both cutoff checks for
every actual nonprincipal character of a scanned divisor. -/
theorem exists_matching_accepted_packet (m U N : PTm n) (e : Fin n → ℕ)
    (hm : 0 < termValue m e) (ha : termValue (generatedBitUpTo m U N) e = 1)
    {q : ℕ} [NeZero q] (hq : q ∈ (termValue m e).divisors) (hqU : q ≤ termValue U e)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    ∃ i : ℕ,
      let up := fun t : PTm n => Syn.shift (Syn.shift t)
      let v := Fin.cases i (Fin.cases q e)
      let qT : PTm (n+2) := var 1
      let p := packetAt (up (tables U)) qT (var 0)
      let C := sndT p
      let h := fstT p
      let χT := cast (congrArg (DirichletCharacter ℂ) (show q = termValue qT v from rfl)) χ
      TableMatches C qT h v χT ∧
        0 < termValue h v ∧
        termValue (nonprincipalAt C qT h (up N) (up N)) v = 1 ∧
        termValue (nonprincipalAt C qT h (up N) (two*up N)) v = 1 := by
  let v₁ : Fin (n+1) → ℕ := Fin.cases q e
  let q₁ : PTm (n+1) := var 0
  letI : NeZero (termValue q₁ v₁) := ⟨(NeZero.ne q)⟩
  obtain ⟨i,hi,hmatch⟩ := exists_retained_matching q₁ v₁ χ hχ
  let up := fun t : PTm n => Syn.shift (Syn.shift t)
  let v : Fin (n+2) → ℕ := Fin.cases i v₁
  let qT : PTm (n+2) := var 1
  let iT : PTm (n+2) := var 0
  let p := packetAt (up (tables U)) qT iT
  let C := sndT p
  let h := fstT p
  letI : NeZero (termValue qT v) := ⟨(NeZero.ne q)⟩
  have hqT : termValue qT v = q := rfl
  have hiT : termValue iT v = i := rfl
  have hU₁ : termValue q₁ v₁ < termValue (succ (Syn.shift U)) v₁ := by
    rw [eval_succ,show termValue (Syn.shift U) v₁ = termValue U e from eval_shift _ _ _]
    exact Nat.lt_succ_of_le hqU
  have hU₂ : termValue qT v < termValue (succ (up U)) v := by
    rw [eval_succ,show termValue (up U) v = termValue U e by simp only [up,v,v₁,eval_shift]]
    exact Nat.lt_succ_of_le hqU
  have hi₁ : i < termValue (length (entry (Syn.shift (tables U)) (var 0))) v₁ := by
    have hsh : Syn.shift (tables U) = tables (Syn.shift U) := by simp only [Syn.shift,subst_tables]
    rw [hsh,read_block_length _ q₁ v₁ hU₁]
    exact hi
  have hi₂ : termValue iT v < termValue (count qT) v := by
    rw [← read_block_length (up U) qT v hU₂,hiT,← twice_shifted_tables U,← shifted_block_length (tables U)]
    simpa only [v,eval_shift] using hi₁
  have hp : p = entry (entry (tables (up U)) qT) iT := by
    unfold p packetAt up
    rw [twice_shifted_tables]
  have hfields := read_packet_fields (up U) qT iT v hU₂ hi₂
  have hfields₀ : termValue h v = termValue (totientT qT) v ∧
      termValue C v = termValue (rawTable (rawAt qT iT) qT (totientT qT)) v := by
    simpa only [h,C,hp] using hfields
  have hRaw : termValue (rawAt qT iT) v = termValue (rawAt q₁ (num i)) v₁ := by
    let w : PTm (n+1) := num i
    have hs : Syn.shift (rawAt q₁ w) = rawAt qT (Syn.shift w) := by
      simp only [Syn.shift,subst_rawAt,q₁,qT,Syn.subst_var,Fin.succ_zero_eq_one]
    have hEq : termValue iT v = termValue (Syn.shift w) v := by
      rw [hiT,show termValue (Syn.shift w) v = termValue w v₁ from eval_shift _ _ _]
      exact (eval_numeral i v₁).symm
    exact (read_index_congr qT iT (Syn.shift w) v hEq).trans
      (by rw [← hs]; exact eval_shift _ _ _)
  have hOrder : termValue (totientT qT) v = termValue (totientT q₁) v₁ := by
    rw [read_totientT qT v (NeZero.pos _),read_totientT q₁ v₁ (NeZero.pos _)]
    rfl
  have hmatch₂ : TableMatches (rawTable (rawAt qT iT) qT (totientT qT)) qT (totientT qT) v χ := by
    apply (matches_iff_digit_value _ _ _ _ _).2
    intro a ha
    rw [hRaw,hOrder]
    exact (matches_iff_digit_value _ _ _ _ _).1 hmatch a ha
  have hC := matches_congr C _ h _ qT v χ hfields₀.2 hfields₀.1 hmatch₂
  have hread := (read_familyBitUpTo (tables U) m U N e hm).1 ha q hq hqU i hi₁
  have hchecks := (holds_packetSyntax (up (tables U)) qT iT (up N) v).1 hread
  exact ⟨i,hC,hchecks⟩

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.GeneratedNonprincipalReportGrids
