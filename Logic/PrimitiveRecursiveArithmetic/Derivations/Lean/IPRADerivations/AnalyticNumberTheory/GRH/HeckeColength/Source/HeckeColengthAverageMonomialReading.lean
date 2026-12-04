import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthAverageMomentWeight
import Mathlib.Algebra.Order.Antidiag.Finsupp

/-! The actual retained one-copy monomial words enumerate the original
finite antidiagonal in column-first matrix-variable order. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthAverageMonomialReading

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthAverageMomentWeight (momentProfile)
open HeckeColengthExponentReading (HomogeneousExponents exponentEquiv)
open HeckeColengthExponentWords (exponentCount exponentWords letterCount variableCount degree)
open StandardArithmetic (eval_mul)
open StandardGaussianFiniteFolds (eval_numeral)
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 580000

variable {k : ℕ}

/-- The same finite antidiagonal subtype as the source generic-matrix monomials. -/
abbrev MomentMonomials (K d : ℕ) := ↥((Finset.univ : Finset (Fin K × Fin K)).finsuppAntidiag d)

private theorem profile_values (K d : PTm k) (e : Fin k → ℕ) :
    let P := momentProfile K d
    termValue (letterCount P) e = 1 ∧ termValue (variableCount P) e = termValue K e * termValue K e ∧
      termValue (degree P) e = termValue d e := by
  intro P
  have a := fst_pair (Γ := ([] : List (Fm PTm k))) (pairT one (K*K)) d
  have letter : ([] : List (Fm PTm k)) ⊢[PRAAx] letterCount P ≐ one := a.fstE
  have vars : ([] : List (Fm PTm k)) ⊢[PRAAx] variableCount P ≐ K*K := a.sndE
  have deg : ([] : List (Fm PTm k)) ⊢[PRAAx] degree P ≐ d := snd_pair (pairT one (K*K)) d
  exact ⟨(StandardArithmetic.eval_eq e letter).trans (eval_numeral 1 e),
    (StandardArithmetic.eval_eq e vars).trans (eval_mul K K e), StandardArithmetic.eval_eq e deg⟩

private noncomputable def onlyLetter (K d : PTm k) (e : Fin k → ℕ) : Fin (termValue (letterCount (momentProfile K d)) e) :=
  ⟨0, by rw [(profile_values K d e).1]; decide⟩

private def variableOrder (K d : PTm k) (e : Fin k → ℕ) :
    Fin (termValue K e) × Fin (termValue K e) ≃ Fin (termValue (variableCount (momentProfile K d)) e) :=
  finProdFinEquiv.trans (finCongr (profile_values K d e).2.1.symm)

private theorem digit_read (K d : PTm k) (e : Fin k → ℕ)
    (i : Fin (termValue (exponentCount (momentProfile K d)) e))
    (z : Fin (termValue K e) × Fin (termValue K e)) :
    let P := momentProfile K d
    (exponentEquiv P e i).val (onlyLetter K d e) (variableOrder K d e z) =
      (HeckeColengthExponentReading.wordAt P e i / (termValue d e+2)^(finProdFinEquiv z).val) % (termValue d e+2) := by
  intro P
  change (HeckeColengthExponentReading.wordAt P e i / (termValue (degree P) e+2)^
    ((variableOrder K d e z).val + termValue (variableCount P) e*(onlyLetter K d e).val)) %
      (termValue (degree P) e+2) = _
  simp only [P, (profile_values K d e).2.2, variableOrder, Equiv.trans_apply, finCongr_apply, Fin.val_cast, onlyLetter,
    Nat.mul_zero, Nat.add_zero]

private noncomputable def compiledMomentMonomial (K d : PTm k) (e : Fin k → ℕ)
    (i : Fin (termValue (exponentCount (momentProfile K d)) e)) : MomentMonomials (termValue K e) (termValue d e) := by
  let P := momentProfile K d
  let A := exponentEquiv P e i
  let g : Fin (termValue K e) × Fin (termValue K e) → ℕ := fun z => A.val (onlyLetter K d e) (variableOrder K d e z)
  let γ := Finsupp.equivFunOnFinite.symm g
  refine ⟨γ, Finset.mem_finsuppAntidiag.mpr ⟨?_, Finset.subset_univ _⟩⟩
  have same : (∑ z, γ z) = ∑ b, A.val (onlyLetter K d e) b := by
    simpa [γ, g] using (variableOrder K d e).sum_comp (A.val (onlyLetter K d e))
  exact same.trans ((A.prop (onlyLetter K d e)).trans (profile_values K d e).2.2)

/-- The computed monomial ordinals are exactly the original monomials
of degree `d` in the entries of one generic `K` by `K` matrix. -/
noncomputable def momentMonomialEquiv (K d : PTm k) (e : Fin k → ℕ) :
    Fin (termValue (exponentCount (momentProfile K d)) e) ≃ MomentMonomials (termValue K e) (termValue d e) := by
  let P := momentProfile K d
  let Eqv := exponentEquiv P e
  let C := variableOrder K d e
  let s := onlyLetter K d e
  have unique (z : Fin (termValue (letterCount P) e)) : z = s := Fin.ext (by
    have h := z.isLt
    have letter := (profile_values K d e).1
    change termValue (letterCount P) e = 1 at letter
    change z.val = 0
    omega)
  refine Equiv.ofBijective (compiledMomentMonomial K d e) ⟨?_, ?_⟩
  · intro i j eq
    apply Eqv.injective
    apply Subtype.ext
    funext z b
    rw [unique z]
    obtain ⟨v, rfl⟩ := C.surjective b
    have h := DFunLike.congr_fun (congrArg Subtype.val eq) v
    simpa [compiledMomentMonomial, Eqv, P, C, s] using h
  · intro γ
    let A : HomogeneousExponents (termValue (letterCount P) e) (termValue (variableCount P) e) (termValue (degree P) e) :=
      ⟨fun _ b => γ.val (C.symm b), fun _ => by
        rw [(C.symm.sum_comp (fun v => γ.val v)), (Finset.mem_finsuppAntidiag.mp γ.property).1,
          (profile_values K d e).2.2]⟩
    obtain ⟨i, hi⟩ := Eqv.surjective A
    refine ⟨i, Subtype.ext (Finsupp.ext fun z => ?_)⟩
    change (exponentEquiv P e i).val s (C z) = γ.val z
    change Eqv i = A at hi
    rw [hi]
    exact congrArg γ.val (C.symm_apply_apply z)

/-- Each exponent of the original finite monomial is the corresponding
little-endian digit of the actual retained word. -/
theorem moment_monomial_equiv_reads (K d : PTm k) (e : Fin k → ℕ)
    (i : Fin (termValue (exponentCount (momentProfile K d)) e))
    (z : Fin (termValue K e) × Fin (termValue K e)) :
    (momentMonomialEquiv K d e i).val z =
      (termValue (entry (exponentWords (momentProfile K d)) (num i.val)) e /
        (termValue d e+2)^(finProdFinEquiv z).val) % (termValue d e+2) := by
  change (compiledMomentMonomial K d e i).val z = _
  exact digit_read K d e i z

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthAverageMonomialReading
