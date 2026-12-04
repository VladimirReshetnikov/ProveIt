import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthAverageOrbitIncidence
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthSelectedDeterminant

/-! Decode the original two-block tensor-orbit incidence directly from
radix words, in the same flattened order as the Schur generator. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthAverageOrbitWords

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode subst_sequence)
open HeckeColengthAverageOrbitIncidence (orbitIncidenceBit subst_orbitIncidenceBit orbit_incidence_matches_source)
open HeckeColengthSelectedDeterminant (residueWordVector read_residue_word_vector_at)
open StandardArithmetic (eval_eq_single holds_lt eval_monus eval_mul eval_succ)
open StandardEuclideanReading (eval_eqb)
open StandardGaussianFiniteFolds (eval_numeral)
open TerminalRowMultiplicity (subst_digitRows)
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 420000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def twoBlockBody : PTm 2 := eqb (monus (var 1) (var 0)) zero

/-- The original two-block labels, zero before the block boundary and
one from that boundary onward. -/
def twoBlockWord (K r : PTm k) : PTm k := sequence twoBlockBody K r
ipra_subst twoBlockWord [subst_sequence]

theorem two_block_word_at (K r i : PTm k) (hi : Γ ⊢[PRAAx] lt i K) :
    Γ ⊢[PRAAx] entry (twoBlockWord K r) i ≐ eqb (monus r i) zero := by
  simpa only [twoBlockWord, twoBlockBody, inst2, subst_eqb, PTm.subst_monus, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, ConciseIPRA.PTm.subst_zero] using sequence_decode twoBlockBody hi

theorem two_block_word_reads (K r : PTm k) (e : Fin k → ℕ) (i : Fin (termValue K e)) :
    termValue (entry (twoBlockWord K r) (num i.val)) e = if i.val < termValue r e then 0 else 1 := by
  rw [eval_eq_single e ((holds_lt _ _ e).2 (by simpa only [eval_numeral] using i.isLt))
    (two_block_word_at K r (num i.val) Prf.hyp0), eval_eqb, eval_monus, eval_numeral, show termValue (zero : PTm k) e = 0 from rfl]
  by_cases h : i.val < termValue r e
  · have hh : termValue r e - i.val ≠ 0 := by omega
    simp only [h, hh, if_false, if_true]
  · have hh : termValue r e - i.val = 0 := by omega
    simp only [h, hh, if_false, if_true]

/-- The two tensor-word ordinals and the monomial's radix word determine
one original orbit-generator entry. -/
def orbitWordIncidence (K d r I J M : PTm k) : PTm k :=
  orbitIncidenceBit K d (residueWordVector K d I) (residueWordVector K d J)
    (residueWordVector (succ (succ d)) (K*K) M) (twoBlockWord K r)
ipra_subst orbitWordIncidence [subst_orbitIncidenceBit, residueWordVector, subst_digitRows, subst_twoBlockWord,
  ConciseIPRA.PTm.subst_succ, PTm.subst_mul]

/-- The generated coefficient is exactly the source incidence predicate,
with all tensor letters, block labels and exponent coordinates computed. -/
theorem orbit_word_incidence_reads (K d r I J M : PTm k) (e : Fin k → ℕ) (hK : 0 < termValue K e) :
    let K' := termValue K e
    let d' := termValue d e
    let base := d'+2
    let decode (X : PTm k) (l : Fin d') : Fin K' :=
      ⟨(termValue X e / K'^l.val) % K', Nat.mod_lt _ hK⟩
    let τ (i : Fin K') : ℕ := if i.val < termValue r e then 0 else 1
    let exp (z : Fin K' × Fin K') : ℕ := (termValue M e / base^(finProdFinEquiv z).val) % base
    termValue (orbitWordIncidence K d r I J M) e = 1 ↔
      (∀ z, (∑ l : Fin d', Finsupp.single (decode J l, decode I l) (1 : ℕ)) z = exp z) ∧
      ∀ l : Fin d', τ (decode I l) = τ (decode J l) := by
  intro K' d' base decode τ exp
  let γ : Fin K' × Fin K' →₀ ℕ := Finsupp.equivFunOnFinite.symm exp
  have hγ (z : Fin K' × Fin K') : γ z = exp z := by simp [γ]
  let P := residueWordVector K d I
  let Q := residueWordVector K d J
  let A := residueWordVector (succ (succ d)) (K*K) M
  let B := twoBlockWord K r
  have hI (l : Fin d') : termValue (entry P (num l.val)) e = (decode I l).val :=
    read_residue_word_vector_at K d I e hK l
  have hJ (l : Fin d') : termValue (entry Q (num l.val)) e = (decode J l).val :=
    read_residue_word_vector_at K d J e hK l
  have hA (z : Fin K' × Fin K') : termValue (entry A (num (finProdFinEquiv z).val)) e = γ z := by
    have dim : termValue (K*K) e = K'*K' := eval_mul K K e
    let z' : Fin (termValue (K*K) e) := Fin.cast dim.symm (finProdFinEquiv z)
    have hpos : 0 < termValue (succ (succ d)) e := by simp only [eval_succ]; omega
    have reads := read_residue_word_vector_at (succ (succ d)) (K*K) M e hpos z'
    rw [hγ]
    simpa only [A, base, exp, z', Fin.val_cast, eval_succ, d', Nat.add_assoc] using reads
  have hB (i : Fin K') : termValue (entry B (num i.val)) e = τ i := two_block_word_reads K r e i
  refine (orbit_incidence_matches_source K d P Q A B e (decode I) (decode J) γ τ hI hJ hA hB).trans ?_
  exact ⟨fun ⟨h, ht⟩ => ⟨fun z => (DFunLike.congr_fun h z).trans (hγ z), ht⟩,
    fun ⟨h, ht⟩ => ⟨Finsupp.ext fun z => (h z).trans (hγ z).symm, ht⟩⟩

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthAverageOrbitWords
