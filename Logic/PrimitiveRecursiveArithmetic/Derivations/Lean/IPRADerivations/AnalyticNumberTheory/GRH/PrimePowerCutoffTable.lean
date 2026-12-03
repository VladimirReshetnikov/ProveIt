import IPRADerivations.AnalyticNumberTheory.GRH.PrimePowerComparator
import IPRADerivations.AnalyticNumberTheory.GRH.PrimeTest
import IPRADerivations.Foundations.FilteredEnumerationCode
import IPRADerivations.Foundations.BoundedSyntax

/-!
# The compiled cutoff table of prime powers

Scan the square of side y+1 in radix y+1. Keep the indices with a
prime base, positive exponent and power within the cutoff, and use
the base and power as the two product-comparator fields.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimePowerCutoffTable

open_ipra
open LeanProofs.IPRA.Foundations
open BoundedSyntax (BFm formula bit bit_subst bit_cases bounded_reflection)
open MasterCertificate (entry sequence sequence_decode sequence_length)
open SequenceComposition (length)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PacketLanguage (primeCode)
open PrimePowerComparator (comparatorProduct progressionProducts comparator_product_eq_progression_products)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def baseAt (y i : PTm n) : PTm n := quo i (succ y)
def exponentAt (y i : PTm n) : PTm n := rem i (succ y)
def powerAt (y i : PTm n) : PTm n := pw (baseAt y i) (exponentAt y i)

ipra_subst baseAt [quo, subst_ap2]
ipra_subst exponentAt [rem, subst_ap2]
ipra_subst powerAt [pw, subst_ap2, subst_baseAt, subst_exponentAt]

private def cutoffSyntax : BFm 2 :=
  .and (.le one (ap1 primeCode (baseAt (var 1) (var 0))))
    (.and (.le one (exponentAt (var 1) (var 0))) (.le (powerAt (var 1) (var 0)) (var 1)))

private def keepBody : PTm 2 := bit cutoffSyntax var

private theorem keep_at (y i : PTm n) :
    inst2 keepBody i y = bit cutoffSyntax ![i,y] := by
  simp only [keepBody, inst2, bit_subst, Syn.subst_var]

private theorem keep_iff (y i : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (inst2 keepBody i y ≐ one)
      (le one (ap1 primeCode (baseAt y i)) ⋏ (le one (exponentAt y i) ⋏ le (powerAt y i) y)) := by
  rw [keep_at]
  simpa only [cutoffSyntax, formula, BFm.le, le, Fm.subst_and, Fm.subst_eq, LeanProofs.IPRA.PTm.subst_monus,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, subst_ap1, subst_baseAt, subst_exponentAt,
    subst_powerAt, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
    using bounded_reflection (Γ := Γ) cutoffSyntax ![i,y]

def scanBound (y : PTm n) : PTm n := succ y * succ y
def retainedCount (y : PTm n) : PTm n := FilteredEnumerationCode.count keepBody (scanBound y) y
def retainedIndices (y : PTm n) : PTm n := FilteredEnumerationCode.list keepBody (scanBound y) y

def row (y i : PTm n) : PTm n := pairT (baseAt y i) (powerAt y i)
ipra_subst row [subst_pairT, subst_baseAt, subst_powerAt]

private def rowBody : PTm 2 := row (fstT (var 1)) (entry (sndT (var 1)) (var 0))

/-- The compiled list of exact base-power pairs at the cutoff. -/
def cutoffTable (y : PTm n) : PTm n :=
  sequence rowBody (retainedCount y) (pairT y (retainedIndices y))

/-- The table has one slot for every retained index. -/
theorem cutoff_table_length (y : PTm n) : Γ ⊢[PRAAx] length (cutoffTable y) ≐ retainedCount y :=
  sequence_length _ _ _

/-- At a live index the two stored fields are the original pair. -/
theorem cutoff_table_row (y j : PTm n) (hj : Γ ⊢[PRAAx] lt j (retainedCount y)) :
    Γ ⊢[PRAAx] entry (cutoffTable y) j ≐ row y (entry (retainedIndices y) j) := by
  refine (sequence_decode rowBody (x := pairT y (retainedIndices y)) hj).eqTrans ?_
  simp only [rowBody, inst2, subst_row, subst_fstT, subst_sndT, MasterCertificate.subst_entry,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (row (var 0) (entry (var 1) (var 2)) : PTm 3)
    with [fst_pair y (retainedIndices y), snd_pair y (retainedIndices y), .eqRefl j]

/-- Every live row has a prime base, positive exponent and power within the cutoff. -/
theorem cutoff_retained (y j : PTm n) (hj : Γ ⊢[PRAAx] lt j (retainedCount y)) :
    let i := entry (retainedIndices y) j
    Γ ⊢[PRAAx] Primes.prime (baseAt y i) ⋏ (le one (exponentAt y i) ⋏ le (powerAt y i) y) := by
  let i := entry (retainedIndices y) j
  have h := FilteredEnumerationCode.entry_valid keepBody (scanBound y) y j hj
  have hz : Γ ⊢[PRAAx] neg (bit cutoffSyntax ![i,y] ≐ zero) := by
    simpa only [i, retainedIndices, keep_at] using h
  have on : Γ ⊢[PRAAx] inst2 keepBody i y ≐ one := by
    rw [keep_at]
    exact .orE (BoundedSyntax.bit_cases cutoffSyntax ![i,y]) (.botE _ (.impE hz.wk Prf.hyp0)) Prf.hyp0
  have valid := (keep_iff y i).iffMp on
  exact .andI (prime_of_test valid.andE₁) valid.andE₂

/-- The original scan indices are strictly increasing. -/
theorem cutoff_indices_increasing (y i j : PTm n)
    (hij : Γ ⊢[PRAAx] lt i j) (hj : Γ ⊢[PRAAx] lt j (retainedCount y)) :
    Γ ⊢[PRAAx] lt (entry (retainedIndices y) i) (entry (retainedIndices y) j) :=
  FilteredEnumerationCode.increasing keepBody (scanBound y) y i j hij hj

/-- The rank of the candidate in the original bounded enumeration. -/
def retainedPosition (y i : PTm n) : PTm n := FilteredEnumeration.rank keepBody i y

theorem cutoff_index_listed (y i : PTm n) (hi : Γ ⊢[PRAAx] lt i (scanBound y))
    (hp : Γ ⊢[PRAAx] Primes.prime (baseAt y i)) (hk : Γ ⊢[PRAAx] le one (exponentAt y i))
    (hh : Γ ⊢[PRAAx] le (powerAt y i) y) :
    Γ ⊢[PRAAx] lt (retainedPosition y i) (retainedCount y) ⋏
      entry (retainedIndices y) (retainedPosition y i) ≐ i := by
  have on := (keep_iff y i).iffMpr (.andI (one_le_of_eq_one (test_of_prime hp)) (.andI hk hh))
  have no : Γ ⊢[PRAAx] neg (inst2 keepBody i y ≐ zero) :=
    .impI (BoundedReflection.one_ne_zero _ (on.wk.eqSymm.eqTrans Prf.hyp0))
  exact FilteredEnumerationCode.listed keepBody (scanBound y) y i hi no

/-- Every accepted candidate within the square occurs in the compiled table. -/
theorem cutoff_lists_candidate (y i : PTm n) (hi : Γ ⊢[PRAAx] lt i (scanBound y))
    (hp : Γ ⊢[PRAAx] Primes.prime (baseAt y i)) (hk : Γ ⊢[PRAAx] le one (exponentAt y i))
    (hh : Γ ⊢[PRAAx] le (powerAt y i) y) :
    Γ ⊢[PRAAx] lt (retainedPosition y i) (retainedCount y) ⋏
      entry (cutoffTable y) (retainedPosition y i) ≐ row y i := by
  have atIndex := cutoff_index_listed y i hi hp hk hh
  have same := cutoff_table_row y (retainedPosition y i) atIndex.andE₁
  exact .andI atIndex.andE₁ (same.eqTrans (by
    ipra_congr (row (var 0) (var 1) : PTm 2) with [.eqRefl y, atIndex.andE₂]))

/-- The original divisor progression decomposition on the actual
computed cutoff in iPRA. -/
theorem compiled_cutoff_divisor_product (m y : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] comparatorProduct (cutoffTable y) m (retainedCount y) ≐
      progressionProducts (cutoffTable y) m (retainedCount y) :=
  comparator_product_eq_progression_products _ _ _ hm

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimePowerCutoffTable
