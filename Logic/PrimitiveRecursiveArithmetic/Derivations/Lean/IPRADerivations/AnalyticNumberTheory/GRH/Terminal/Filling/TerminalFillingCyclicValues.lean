import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingCyclotomicReading
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.StandardEuclideanReading

/-!
# Primitive-recursive coefficients of the original unit samples

A unit sample at index `j` substitutes `T^j` into the original coefficient
row in the quotient where `T^(H+1) = 1`. The exponent reduction and the entry
fold are primitive recursive. The standard-model reading gives exactly the
previously verified complex evaluation at the chosen unit node.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingCyclicValues

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (naturalTerms termValue)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum (sum subst_sum)
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero subst_qzero)
open LeanProofs.IPRA.Analysis.RationalArithmetic (select subst_select select_one select_zero)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open StandardArithmetic (eval_rem eval_mul eval_succ eval_eq_single)
open StandardGaussian (readGaussian readGaussian_congr)
open StandardGaussianFiniteFolds (eval_numeral read_sum read_qzero read_eq_of_value_eq)
open TerminalFillingCyclotomicReading (unitNode coefficientUnitSample)
open TerminalFillingPolynomialRows (commonHorizon coefficientTable)

open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 350000

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The exponent of `T` after substituting `T^j` into a monomial of degree `a`. -/
def cyclicExponent (H j a : PTm n) : PTm n := rem (j * a) (succ H)

ipra_subst cyclicExponent [rem, subst_ap2, PTm.subst_mul, PTm.subst_succ]

/-- The folded exponent is a live slot of the original coefficient horizon. -/
theorem cyclic_exponent_live (H j a : PTm n) : Γ ⊢[PRAAx] lt (cyclicExponent H j a) (succ H) :=
  (div_mod_at (x := j*a) (.eqRefl (succ H))).andE₂

private def cyclicTerm (C H j l a : PTm n) : PTm n :=
  select (eqb (cyclicExponent H j a) l) qzero (entry C a)

ipra_subst cyclicTerm [subst_select, subst_eqb, subst_cyclicExponent, subst_qzero, subst_entry]

private def cyclicData (C H j l : PTm n) : PTm n := pairT C (pairT H (pairT j l))

ipra_subst cyclicData [subst_pairT]

private def cyclicBody : PTm 2 :=
  cyclicTerm (fstT (var 1)) (fstT (sndT (var 1))) (fstT (sndT (sndT (var 1))))
    (sndT (sndT (sndT (var 1)))) (var 0)

/-- Coefficient at slot `l` after substitution `T ↦ T^j` and cyclic reduction. -/
def cyclicCoefficient (C H j l : PTm n) : PTm n := sum cyclicBody (succ H) (cyclicData C H j l)

ipra_subst cyclicCoefficient [subst_sum, PTm.subst_succ, subst_cyclicData]

private theorem cyclic_body_at (C H j l a : PTm n) :
    Γ ⊢[PRAAx] inst2 cyclicBody a (cyclicData C H j l) ≐ cyclicTerm C H j l a := by
  simp only [cyclicBody, inst2, subst_cyclicTerm, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, cyclicData]
  have tail := snd_pair (Γ := Γ) C (pairT H (pairT j l))
  have jt := (congrSnd tail).eqTrans (snd_pair H (pairT j l))
  ipra_congr (cyclicTerm (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [fst_pair C (pairT H (pairT j l)), (congrFst tail).eqTrans (fst_pair H (pairT j l)),
      (congrFst jt).eqTrans (fst_pair j l), (congrSnd jt).eqTrans (snd_pair j l), .eqRefl a]

private theorem read_cyclic_term {k : ℕ} (C H j l a : PTm k) (e : Fin k → ℕ) :
    readGaussian (cyclicTerm C H j l a) e =
      if (termValue j e * termValue a e) % (termValue H e + 1) = termValue l e
      then readGaussian (entry C a) e else 0 := by
  let bit := eqb (cyclicExponent H j a) l
  have pos : 0 < termValue (succ H) e := by rw [eval_succ]; exact Nat.succ_pos _
  have value : termValue bit e =
      if (termValue j e * termValue a e) % (termValue H e + 1) = termValue l e then 1 else 0 := by
    rw [StandardEuclideanReading.eval_eqb, cyclicExponent, eval_rem _ _ _ pos, eval_mul, eval_succ]
  split
  · have on : naturalTerms.Holds (bit ≐ one) e := by
      change termValue bit e = termValue one e
      rw [value, if_pos ‹_›]
      rfl
    exact read_eq_of_value_eq e (eval_eq_single e on (select_one _ _ _ Prf.hyp0))
  · have off : naturalTerms.Holds (bit ≐ zero) e := by
      change termValue bit e = termValue zero e
      rw [value, if_neg ‹_›]
      rfl
    exact (read_eq_of_value_eq e (eval_eq_single e off (select_zero _ _ _ Prf.hyp0))).trans (read_qzero e)

/-- Read the actual folded coefficient as the exact sum over its original exponents. -/
theorem read_cyclic_coefficient {k : ℕ} (C H j l : PTm k) (e : Fin k → ℕ) :
    readGaussian (cyclicCoefficient C H j l) e =
      ∑ a ∈ Finset.range (termValue H e + 1),
        if (termValue j e * a) % (termValue H e + 1) = termValue l e
        then readGaussian (entry C (num a)) e else 0 := by
  unfold cyclicCoefficient
  rw [read_sum, eval_succ]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [readGaussian_congr e (cyclic_body_at C H j l (num a))]
  simpa only [eval_numeral] using read_cyclic_term C H j l (num a) e

/-- At any primitive base root the cycled vector reads the evaluation of the
same coefficient row at the corresponding power of the root. -/
theorem read_cyclic_value {k : ℕ} (C H j : PTm k) (e : Fin k → ℕ) (ζ : ℂ)
    (root : ζ ^ (termValue H e + 1) = 1) :
    let M := termValue H e + 1
    (∑ l ∈ Finset.range M, readGaussian (cyclicCoefficient C H j (num l)) e * ζ ^ l) =
      ∑ a ∈ Finset.range M, readGaussian (entry C (num a)) e * (ζ ^ termValue j e) ^ a := by
  intro M
  classical
  simp only [read_cyclic_coefficient, eval_numeral, M, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  let l := termValue j e * a % M
  have hl : l ∈ Finset.range M := Finset.mem_range.2 (Nat.mod_lt _ (Nat.succ_pos _))
  rw [Finset.sum_eq_single_of_mem l hl]
  · have hit : termValue j e * a % (termValue H e + 1) = l := rfl
    rw [if_pos hit]
    change readGaussian (entry C (num a)) e * ζ ^ l =
      readGaussian (entry C (num a)) e * (ζ ^ termValue j e) ^ a
    rw [← pow_mul, pow_eq_pow_mod (termValue j e * a) root]
  · intro j' _ miss
    have hf : termValue j e * a % (termValue H e + 1) ≠ j' := Ne.symm miss
    simp [hf]

/-- The actual coefficient row of a coded marking samples exactly through its
primitive-recursive cyclic representation. -/
theorem read_filling_cyclic_unit_sample {k : ℕ} (F B b d r s : PTm k) (e : Fin k → ℕ)
    (i : Fin (termValue s e)) (j : Fin (termValue (commonHorizon F B b d r s) e + 1)) :
    let H := commonHorizon F B b d r s
    let C := entry (coefficientTable B b d s H) (num i.val)
    let ζ := Complex.exp (2 * Real.pi * Complex.I / (termValue H e + 1 : ℕ))
    (∑ l ∈ Finset.range (termValue H e + 1), readGaussian (cyclicCoefficient C H (num j.val) (num l)) e * ζ ^ l) =
      coefficientUnitSample F B b d r s e i j := by
  intro H C ζ
  have root : ζ ^ (termValue H e + 1) = 1 :=
    (Complex.isPrimitiveRoot_exp _ (Nat.succ_ne_zero _)).pow_eq_one
  rw [read_cyclic_value C H (num j.val) e ζ root, ← Fin.sum_univ_eq_sum_range]
  simp only [H, C, ζ, coefficientUnitSample, unitNode, cell, eval_numeral]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingCyclicValues
