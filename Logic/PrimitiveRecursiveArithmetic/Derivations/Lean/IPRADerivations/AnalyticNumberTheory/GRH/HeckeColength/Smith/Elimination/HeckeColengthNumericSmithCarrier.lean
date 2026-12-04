import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthPrescribedCarrierReading
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthIrreducibleWordReading

/-! Interpret the carrier from the two original bounded source words. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthNumericSmithCarrier

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.ConciseIPRA.PTm (app)
open PacketLanguage (primeCode value value_primeCode)
open RiemannIPRA (termValue naturalTerms)
open StandardArithmetic (holds_le holds_lt eval_pw eval_succ eval_sumF eval_inst2)
open StandardGaussianFiniteFolds (eval_numeral)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthColumnPrefixDeterminant (columnExponentSum)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord)
open HeckeColengthIrreducibleWordReading (first_monic_irreducible_word_reads)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthMonicTensorReading (residueMonicPolynomial)
open HeckeColengthMonicWordLift (prescribedMonicWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedSmithInput (packedSmithInput)
open HeckeColengthPrescribedCarrierReading (read_prescribed_packed_smith_carrier)
open HeckeColengthRawWordEdge (readRawRow)
open HeckeColengthRectangularPrefix (rectangularCoefficientPrefix)
open HeckeColengthRectangularQuotientReading (readRectangularResidueMatrix)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open HeckeColengthSelectedDeterminant (residueWordVector read_residue_word_vector_at)

set_option autoImplicit false
set_option maxHeartbeats 620000

open scoped BigOperators

variable {k : ℕ} {e : Fin k → ℕ} {R : Type*} [CommRing R]

/-- Read the packed Smith exponent word in the source base `H+2`. -/
def packedSmithExponents (H X r : PTm k) : PTm k := residueWordVector (succ (succ H)) r X

theorem read_packed_smith_exponent (H X r : PTm k) (j : Fin (termValue r e)) :
    termValue (entry (packedSmithExponents H X r) (num j.val)) e =
      (termValue X e / (termValue H e + 2)^j.val) % (termValue H e + 2) := by
  have pos : 0 < termValue (succ (succ H)) e := by simp only [eval_succ]; omega
  simpa only [packedSmithExponents, eval_succ, Nat.add_assoc] using
    read_residue_word_vector_at (succ (succ H)) r X e pos j

theorem read_packed_smith_exponent_sum (H X r : PTm k) :
    termValue (columnExponentSum (packedSmithExponents H X r) r) e =
      ∑ j : Fin (termValue r e), (termValue X e / (termValue H e + 2)^j.val) % (termValue H e + 2) := by
  let V := packedSmithExponents H X r
  let f : PTm 2 := entry (var 1) (var 0)
  change termValue (ap2 (sumF f) r V) e = _
  rw [eval_sumF, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_lhs => rw [← eval_numeral j.val e, ← eval_inst2]
  have term : inst2 f (num j.val) V = entry V (num j.val) := by
    simp only [f, inst2, subst_entry, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [term, read_packed_smith_exponent]

private theorem prime_test_holds (p : PTm k) (hp : (termValue p e).Prime) :
    naturalTerms.Holds (le one (ap1 primeCode p)) e := by
  have eval : termValue (ap1 primeCode p) e = value primeCode (fun _ => termValue p e) := by
    rw [ap1, termValue]
    congr 1
    funext i
    fin_cases i
    rfl
  have yes : termValue (ap1 primeCode p) e = 1 := by
    rw [eval, value_primeCode]
    exact ⟨hp.two_le, fun t ht lt hmod => by
      rcases hp.eq_one_or_self_of_dvd t (Nat.dvd_of_mod_eq_zero hmod) with small | large <;> omega⟩
  exact (holds_le _ _ e).2 (by rw [show termValue (one : PTm k) e = 1 from eval_numeral 1 e, yes])

/-- A numerical source packet needs the original projection word,
the bounded exponent word and the prescribed root in the actual
quotient. The literal object program supplies both carrier checks. -/
theorem read_numeric_packed_smith_carrier (p D S W X n r H : PTm k)
    (hp : (termValue p e).Prime) (hd : 0 < termValue D e) (hn : 0 < termValue n e)
    (budget : (∑ j : Fin (termValue r e), (termValue X e / (termValue H e + 2)^j.val) %
      (termValue H e + 2)) ≤ termValue H e) :
    let E := packedSmithExponents H X r
    let q := pw p (succ H)
    let F := prescribedMonicWord p (succ H) D
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let d := width P
    let A := packedSmithInput P W n r
    let B := rectangularCoefficientPrefix P C A p E n r r
    ∀ (φ : ZMod (termValue (modulus P) e) →+* R) (z : R),
      Polynomial.eval₂ φ z
        (residueMonicPolynomial (termValue (modulus P) e) (termValue d e) (termValue F e)) = 0 →
      let basis := fun l : Fin (termValue d e) => z^l.val
      let U := readRectangularResidueMatrix φ B n n d basis
      let Y : Matrix (Fin (termValue n e)) (Fin (termValue r e)) R :=
        fun i j => readRawRow φ W (num j.val + r*num i.val) basis
      U.det ∣ (termValue p e : R)^termValue H e ∧
      ∀ i j, (termValue p e : R)^((termValue X e / (termValue H e + 2)^j.val) % (termValue H e + 2)) ∣
        (U * Y) i j := by
  intro E q F C P d A B φ z root basis U Y
  letI : Fact (termValue p e).Prime := ⟨hp⟩
  let D₀ := le one D
  let n₀ := le one n
  let ok := lt (firstMonicIrreducibleWord p D) (pw p D)
  let cap := le (columnExponentSum E r) H
  let test := le one (ap1 primeCode p)
  let Γ := [cap, n₀, ok, D₀, test]
  have hD : naturalTerms.Holds D₀ e := (holds_le _ _ e).2 (by rw [show termValue (one : PTm k) e = 1 from eval_numeral 1 e]; exact hd)
  have hN : naturalTerms.Holds n₀ e := (holds_le _ _ e).2 (by rw [show termValue (one : PTm k) e = 1 from eval_numeral 1 e]; exact hn)
  have found : naturalTerms.Holds ok e :=
    (holds_lt _ _ e).2 (by rw [eval_pw]; exact (first_monic_irreducible_word_reads p D e hd).1)
  have hCap : naturalTerms.Holds cap e := (holds_le _ _ e).2 (by rw [read_packed_smith_exponent_sum]; exact budget)
  have hTest : naturalTerms.Holds test e := prime_test_holds p hp
  have hΓ : ∀ f ∈ Γ, naturalTerms.Holds f e := by simp [Γ, hCap, hN, found, hD, hTest]
  have read := read_prescribed_packed_smith_carrier (Γ := Γ) p D S W E n r H
    Prf.hyp0.wk.wk.wk.wk Prf.hyp0.wk.wk.wk Prf.hyp0.wk.wk Prf.hyp0.wk Prf.hyp0 hΓ φ z root
  exact ⟨read.2.1, fun i j => by simpa only [E, read_packed_smith_exponent] using read.2.2 i j⟩

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthNumericSmithCarrier
