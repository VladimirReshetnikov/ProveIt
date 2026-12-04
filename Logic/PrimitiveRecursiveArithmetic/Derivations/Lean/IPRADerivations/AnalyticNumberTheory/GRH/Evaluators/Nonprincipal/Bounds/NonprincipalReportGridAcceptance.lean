import IPRADerivations.AnalyticNumberTheory.GRH.Certificates.Reports.ReportGridAcceptance

/-!
# Executable nonprincipal report grids over supplied exponent tables

An outer sequence is indexed by the positive divisors. Each inner
sequence lists pairs of exponent order and table. The verifier tests each
supplied table at both report cutoffs, at the computed Jensen resolution.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalReportGridAcceptance

open_ipra
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula bit bounded_reflection)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open OneSidedReportScaleTerms (reportLT reportJT read_reportLT read_reportJT)
open CountedGridResolutionTerm (resolutionT read_resolutionT)
open WiderBoxCountedMargin (resolution_pos)
open StandardArithmetic (holds_lt holds_le eval_shift eval_var)
open RightGridAcceptance (nonprincipalBit nonprincipal_verify read_nonprincipalBit)
open ReportGridAcceptance (divisorFamilySyntaxUpTo holds_divisorFamily_formula_upTo)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The actual rational check at one cutoff with the order and table supplied. -/
def nonprincipalAt (C q h N y : PTm n) : PTm n :=
  let J := reportJT q y
  let L := reportLT N
  let H := J+num 8
  nonprincipalBit C q h J L H (resolutionT q L H)

/-- The exact formula checked at one cutoff, with arbitrary object inputs. -/
theorem nonprincipalAt_verify (C q h N y : PTm n) :
    let J := reportJT q y
    let L := reportLT N
    let H := J+num 8
    Γ ⊢[PRAAx] Fm.iff (nonprincipalAt C q h N y ≐ one)
      (NonprincipalExponentGridFormula.gridFormula C q h J L H (resolutionT q L H)) :=
  nonprincipal_verify _ _ _ _ _ _ _

/-- Reading an accepted object term supplies the actual finite grid certificate. -/
theorem read_nonprincipalAt (C q h N y : PTm n) (e : Fin n → ℕ)
    (hq : 0 < termValue q e) :
    let J := reportJT q y
    let L := reportLT N
    let H := J+num 8
    termValue (nonprincipalAt C q h N y) e = 1 ↔
      NonprincipalExponentRightBox.GridCertified C q h J L H (resolutionT q L H) e := by
  apply read_nonprincipalBit _ _ _ _ _ _ _ e hq
  · rw [read_reportLT]
    exact Nat.succ_pos _
  · rw [read_resolutionT]
    exact resolution_pos _ _ _

/-- A supplied packet at divisor index q and table index i. -/
def packetAt (tables q i : PTm n) : PTm n := entry (entry tables q) i

/-- The conditions checked for a single selected packet at both cutoffs. -/
def packetSyntax (tables q i N : PTm n) : BFm n :=
  let p := packetAt tables q i
  let h := fstT p
  let C := sndT p
  .and (.le one h) (.and (.eq (nonprincipalAt C q h N N) one)
    (.eq (nonprincipalAt C q h N (two*N)) one))

private theorem holds_order_and_bits (h a b : PTm n) (e : Fin n → ℕ) :
    naturalTerms.Holds (formula (.and (.le one h) (.and (.eq a one) (.eq b one)))) e ↔
      0 < termValue h e ∧ termValue a e = 1 ∧ termValue b e = 1 := by
  change (naturalTerms.Holds (le one h) e ∧
      termValue a e = termValue (one : PTm n) e ∧ termValue b e = termValue (one : PTm n) e) ↔ _
  rw [holds_le,show termValue (one : PTm n) e = 1 from rfl]
  exact Iff.rfl

/-- A selected packet passes exactly when its order is positive and both cutoff bits accept. -/
theorem holds_packetSyntax (tables q i N : PTm n) (e : Fin n → ℕ) :
    let h := fstT (packetAt tables q i)
    let C := sndT (packetAt tables q i)
    naturalTerms.Holds (formula (packetSyntax tables q i N)) e ↔
      0 < termValue h e ∧
      termValue (nonprincipalAt C q h N N) e = 1 ∧
      termValue (nonprincipalAt C q h N (two*N)) e = 1 := by
  unfold packetSyntax
  exact holds_order_and_bits _ _ _ e

/-- The bounded scan of all supplied packets on positive divisors up to U. -/
def familySyntaxUpTo (tables m U N : PTm n) : BFm n :=
  let up := fun t : PTm n => Syn.shift (Syn.shift t)
  divisorFamilySyntaxUpTo m U (.all (length (entry (Syn.shift tables) (var 0)))
    (packetSyntax (up tables) (var 1) (var 0) (up N)))

/-- The scan of all supplied packets on every positive divisor. -/
def familySyntax (tables m N : PTm n) : BFm n := familySyntaxUpTo tables m m N

/-- Primitive-recursive acceptance for the supplied family up to U. -/
def familyBitUpTo (tables m U N : PTm n) : PTm n := bit (familySyntaxUpTo tables m U N) var

/-- Primitive-recursive acceptance for the whole supplied family. -/
def familyBit (tables m N : PTm n) : PTm n := familyBitUpTo tables m m N

/-- At arbitrary object inputs the bounded scan has exactly its supplied-packet specification. -/
theorem family_verify_upTo (tables m U N : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (familyBitUpTo tables m U N ≐ one) (formula (familySyntaxUpTo tables m U N)) := by
  simpa only [familyBitUpTo,Fm.subst_id] using
    bounded_reflection (Γ := Γ) (familySyntaxUpTo tables m U N) var

/-- At arbitrary object inputs the full scan has exactly its supplied-packet specification. -/
theorem family_verify (tables m N : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (familyBit tables m N ≐ one) (formula (familySyntax tables m N)) :=
  family_verify_upTo tables m m N

private theorem holds_all_packets (T N : PTm n) (q : ℕ) (e : Fin n → ℕ) :
    let up := fun t : PTm n => Syn.shift (Syn.shift t)
    let B := packetSyntax (up T) (var 1) (var 0) (up N)
    naturalTerms.Holds (formula (.all (length (entry (Syn.shift T) (var 0))) B)) (Fin.cases q e) ↔
      ∀ i < termValue (length (entry (Syn.shift T) (var 0))) (Fin.cases q e),
        naturalTerms.Holds (formula B) (Fin.cases i (Fin.cases q e)) := by
  change (∀ i, naturalTerms.Holds (lt (var 0) (Syn.shift (length (entry (Syn.shift T) (var 0)))))
    (Fin.cases i (Fin.cases q e)) → _) ↔ _
  simp only [holds_lt,eval_shift,eval_var,Fin.cases_zero]

/-- Standard semantics of the executable bounded scan over the supplied packets. -/
theorem read_familyBitUpTo (T m U N : PTm n) (e : Fin n → ℕ) (hm : 0 < termValue m e) :
    let up := fun t : PTm n => Syn.shift (Syn.shift t)
    termValue (familyBitUpTo T m U N) e = 1 ↔
      ∀ q ∈ (termValue m e).divisors, q ≤ termValue U e →
        ∀ i < termValue (length (entry (Syn.shift T) (var 0))) (Fin.cases q e),
          naturalTerms.Holds (formula (packetSyntax (up T) (var 1) (var 0) (up N)))
            (Fin.cases i (Fin.cases q e)) := by
  let up := fun t : PTm n => Syn.shift (Syn.shift t)
  let B := BFm.all (length (entry (Syn.shift T) (var 0))) (packetSyntax (up T) (var 1) (var 0) (up N))
  have hbit := naturalTerms_sound (family_verify_upTo (Γ := []) T m U N) e (by simp)
  have hspec := holds_divisorFamily_formula_upTo m U B e
  constructor
  · intro ha q hq hqU i hi
    have h := hspec.1 (hbit.1 ha) q (Nat.pos_of_mem_divisors hq) hqU (Nat.dvd_of_mem_divisors hq)
    exact (holds_all_packets T N q e).1 h i hi
  · intro ha
    apply hbit.2
    apply hspec.2
    intro q _ hqU hq
    exact (holds_all_packets T N q e).2 (ha q (Nat.mem_divisors.2 ⟨hq,hm.ne'⟩) hqU)

/-- Standard semantics of the full executable scan over the supplied packets. -/
theorem read_familyBit (T m N : PTm n) (e : Fin n → ℕ) (hm : 0 < termValue m e) :
    let up := fun t : PTm n => Syn.shift (Syn.shift t)
    termValue (familyBit T m N) e = 1 ↔
      ∀ q ∈ (termValue m e).divisors,
        ∀ i < termValue (length (entry (Syn.shift T) (var 0))) (Fin.cases q e),
          naturalTerms.Holds (formula (packetSyntax (up T) (var 1) (var 0) (up N)))
            (Fin.cases i (Fin.cases q e)) := by
  refine (read_familyBitUpTo T m m N e hm).trans ⟨?_,?_⟩
  · intro h q hq
    exact h q hq (Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors hq))
  · intro h q hq _
    exact h q hq

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalReportGridAcceptance
