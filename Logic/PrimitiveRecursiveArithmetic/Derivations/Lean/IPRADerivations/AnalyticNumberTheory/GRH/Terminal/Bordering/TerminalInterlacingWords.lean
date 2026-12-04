import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Bordering.TerminalBorderingColumns

/-!
# Enumerate the bounded interlacing exponent choices

The slot at index `i` is bounded by the number of columns of the
eliminated row's colour and height `i + 1`. The stored codes are the
increasing list of words satisfying precisely those bounds.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalInterlacingWords

open_ipra exports
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Foundations
open BoundedSyntax (BFm formula formula_subst bit bit_subst bit_cases bounded_reflection)
open MasterCertificate (entry)
open SequenceComposition (length)
open TerminalBorderingColumns
  (heightBound columnCount exponentRadix exponentDigit heightCount subst_heightBound subst_columnCount
    subst_exponentDigit subst_heightCount subst_exponentRadix)

open scoped Fm

set_option autoImplicit false
set_option maxHeartbeats 200000

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The exponent constraints in the original positive-height groups. -/
def interlacingSyntax (p w : PTm n) : BFm n :=
  .all (heightBound p)
    (.le (exponentDigit (Syn.shift p) (Syn.shift w) (var 0))
      (heightCount (Syn.shift p) (succ (var 0)) (Syn.shift (columnCount p))))

private theorem interlacing_syntax_subst {m : ℕ} (p w : PTm n) (σ : Fin n → PTm m) :
    (interlacingSyntax p w).subst σ = interlacingSyntax (Syn.subst σ p) (Syn.subst σ w) := by
  simp only [interlacingSyntax, BFm.subst, BFm.le, subst_heightBound,
    LeanProofs.IPRA.PTm.subst_monus, ConciseIPRA.PTm.subst_zero, subst_exponentDigit,
    subst_heightCount, ConciseIPRA.PTm.subst_succ, Syn.subst_var, Syn.up_zero,
    BoundedFormulas.subst_up_shift', subst_columnCount]

def interlacingFormula (p w : PTm n) : Fm PTm n := formula (interlacingSyntax p w)

private def checker : BFm 2 := interlacingSyntax (var 1) (var 0)

def interlacingBit (p w : PTm n) : PTm n := bit checker ![w, p]

theorem interlacing_reflection (p w : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (interlacingBit p w ≐ one) (interlacingFormula p w) := by
  simpa only [interlacingBit, interlacingFormula, checker, ← formula_subst, interlacing_syntax_subst,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one] using
    bounded_reflection checker ![w, p]

private def keepBody : PTm 2 := bit checker var

private theorem keep_at (p w : PTm n) : inst2 keepBody w p = interlacingBit p w := by
  simp only [keepBody, interlacingBit, inst2, bit_subst, Syn.subst_var]

/-- All words of length at most the chosen height horizon fit below this bound. -/
def wordBound (p : PTm n) : PTm n := pw (exponentRadix p) (heightBound p)

def interlacingCount (p : PTm n) : PTm n :=
  FilteredEnumerationCode.count keepBody (wordBound p) p

def interlacingWords (p : PTm n) : PTm n :=
  FilteredEnumerationCode.list keepBody (wordBound p) p

def interlacingPosition (p w : PTm n) : PTm n := FilteredEnumeration.rank keepBody w p

ipra_subst wordBound [subst_exponentRadix, subst_heightBound]
ipra_subst interlacingCount [FilteredEnumerationCode.subst_count, subst_wordBound]
ipra_subst interlacingWords [FilteredEnumerationCode.subst_list, subst_wordBound]

theorem interlacing_words_length (p : PTm n) :
    Γ ⊢[PRAAx] length (interlacingWords p) ≐ interlacingCount p :=
  FilteredEnumerationCode.list_length _ _ _

theorem retained_word_bound (p r : PTm n) (hr : Γ ⊢[PRAAx] lt r (interlacingCount p)) :
    Γ ⊢[PRAAx] lt (entry (interlacingWords p) r) (wordBound p) :=
  FilteredEnumerationCode.entry_bound _ _ _ _ hr

theorem retained_interlacing (p r : PTm n) (hr : Γ ⊢[PRAAx] lt r (interlacingCount p)) :
    Γ ⊢[PRAAx] interlacingFormula p (entry (interlacingWords p) r) := by
  have on : Γ ⊢[PRAAx] neg (interlacingBit p (entry (interlacingWords p) r) ≐ zero) := by
    simpa only [keep_at, interlacingWords] using
      FilteredEnumerationCode.entry_valid keepBody (wordBound p) p r hr
  refine .orE (bit_cases checker ![entry (interlacingWords p) r, p])
    (.botE _ (.impE on.wk Prf.hyp0)) ?_
  exact (interlacing_reflection p (entry (interlacingWords p) r)).iffMp Prf.hyp0

theorem interlacing_words_increasing (p r s : PTm n) (hrs : Γ ⊢[PRAAx] lt r s)
    (hs : Γ ⊢[PRAAx] lt s (interlacingCount p)) :
    Γ ⊢[PRAAx] lt (entry (interlacingWords p) r) (entry (interlacingWords p) s) :=
  FilteredEnumerationCode.increasing keepBody (wordBound p) p r s hrs hs

theorem listed_interlacing (p w : PTm n) (bound : Γ ⊢[PRAAx] lt w (wordBound p))
    (admissible : Γ ⊢[PRAAx] interlacingFormula p w) :
    Γ ⊢[PRAAx] lt (interlacingPosition p w) (interlacingCount p) ⋏
      entry (interlacingWords p) (interlacingPosition p w) ≐ w := by
  apply FilteredEnumerationCode.listed keepBody (wordBound p) p w bound
  rw [keep_at]
  have h := (interlacing_reflection p w).iffMpr admissible
  exact .impI (BoundedReflection.one_ne_zero _ (h.wk.eqSymm.eqTrans Prf.hyp0))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalInterlacingWords
