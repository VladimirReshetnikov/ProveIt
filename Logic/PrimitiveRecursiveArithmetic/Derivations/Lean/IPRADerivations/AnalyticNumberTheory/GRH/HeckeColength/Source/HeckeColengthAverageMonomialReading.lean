import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthAverageMomentWeight
import Mathlib.Algebra.Order.Antidiag.Finsupp

/-! The actual retained one-copy monomial words enumerate the original
finite antidiagonal in column-first matrix-variable order. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthAverageMonomialReading

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val cof_eq cof_not_dvd)
open HeckeColengthAverageMomentWeight (momentProfile momentWeight momentDenominator moment_denominator_reads
  moment_denominator_budget moment_weight_mul_cofactor)
open HeckeColengthExponentReading (HomogeneousExponents exponentEquiv)
open HeckeColengthExponentWords (exponentCount exponentWords letterCount variableCount degree)
open StandardArithmetic (eval_mul eval_pw eval_rem holds_le holds_lt holds_prime_of_prime eval_monus)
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

/-- The computed denominator is the multinomial of the actual retained
source monomial with the printed order of matrix variables. -/
theorem moment_denominator_matches_source (K d : PTm k) (e : Fin k → ℕ)
    (i : Fin (termValue (exponentCount (momentProfile K d)) e)) :
    termValue (momentDenominator K d (num i.val)) e = (momentMonomialEquiv K d e i).val.multinomial := by
  let P := momentProfile K d
  let A := exponentEquiv P e i
  let C := variableOrder K d e
  let s := onlyLetter K d e
  obtain ⟨j, hj, read⟩ := moment_denominator_reads K d e i
  have same : s = j := Fin.ext hj.symm
  rw [← same] at read
  rw [read, Finsupp.multinomial_eq_of_support_subset (Finset.subset_univ _)]
  let γ := (momentMonomialEquiv K d e i).val
  have readγ (u : Fin (termValue K e) × Fin (termValue K e)) : γ u = A.val s (C u) := by
    simp [γ, momentMonomialEquiv, compiledMomentMonomial, A, C, s, P]
  change Nat.multinomial Finset.univ (A.val s) = Nat.multinomial Finset.univ γ
  unfold Nat.multinomial
  rw [← C.sum_comp (A.val s), ← C.prod_comp (fun b => (A.val s b).factorial)]
  simp only [readγ]

/-- The literal unit cofactor and moment weight supply the exact integer
residue equation used by the original native trace. -/
theorem moment_weight_cofactor_matches_source (p K d f h : PTm k) (e : Fin k → ℕ)
    (hp : Nat.Prime (termValue p e)) (hd : termValue d e < (termValue p e)^(termValue f e))
    (i : Fin (termValue (exponentCount (momentProfile K d)) e)) :
    let I : PTm k := num i.val
    let B := momentDenominator K d I
    let V := val p B
    let U := quo B (pw p V)
    let W := momentWeight K d I p h f
    let p' := termValue p e
    let v := termValue V e
    let u := termValue U e
    let a := termValue K e * termValue K e * termValue f e
    (momentMonomialEquiv K d e i).val.multinomial = p'^v*u ∧
      v ≤ a ∧ Nat.Coprime p' u ∧
      (p' : ℤ)^(termValue h e) ∣ (u : ℤ)*(termValue W e : ℤ) - (p' : ℤ)^(a-v) := by
  intro I B V U W p' v u a
  let D := exponentCount (momentProfile K d)
  let Δ := [lt d (pw p f), lt I D, prime p]
  have live := (holds_lt I D e).2 (by simpa only [I, eval_numeral] using i.isLt)
  have degree := (holds_lt d (pw p f) e).2 (by simpa only [eval_pw] using hd)
  have prime := holds_prime_of_prime p e hp
  have ctx : ∀ A ∈ Δ, naturalTerms.Holds A e := by simp [Δ, live, degree, prime]
  have hP : Δ ⊢[PRAAx] Primes.prime p := Prf.hyp1.wk
  have hb := moment_denominator_budget K d I p f hP Prf.hyp1 Prf.hyp0
  have hfac : termValue B e = termValue (pw p V * U) e := naturalTerms_sound (cof_eq (m := B) hP.andE₁) e ctx
  have hbnd := (holds_le V (K*K*f) e).1 (naturalTerms_sound hb.andE₂ e ctx)
  have hpd := naturalTerms_sound (cof_not_dvd hP.andE₁ hb.andE₁) e ctx
  change termValue (rem U p) e ≠ termValue (zero : PTm k) e at hpd
  rw [eval_rem _ _ e hp.pos, show termValue (zero : PTm k) e = 0 from rfl] at hpd
  have cop : Nat.Coprime p' u := hp.coprime_iff_not_dvd.mpr (fun div => hpd (Nat.mod_eq_zero_of_dvd div))
  have hrem : termValue (rem (W*U) (pw p h)) e = termValue (rem (pw p (monus (K*K*f) V)) (pw p h)) e :=
    naturalTerms_sound (moment_weight_mul_cofactor K d I p h f hP Prf.hyp1 Prf.hyp0) e ctx
  have pos : 0 < termValue (pw p h) e := by rw [eval_pw]; exact Nat.pow_pos hp.pos
  simp only [eval_rem _ _ e pos, eval_mul, eval_pw, eval_monus] at hrem
  rw [eval_mul, eval_pw] at hfac
  have den := moment_denominator_matches_source K d e i
  refine ⟨den.symm.trans hfac, by simpa only [a, eval_mul] using hbnd, cop, ?_⟩
  let q := p'^(termValue h e)
  have reduction := congrArg (fun x : ℕ => (x : ZMod q)) hrem
  change (((termValue W e)*u % q : ℕ) : ZMod q) =
    ((p'^(a-v) % q : ℕ) : ZMod q) at reduction
  rw [ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow] at reduction
  have qCast : (q : ℤ) = (p' : ℤ)^(termValue h e) := Nat.cast_pow _ _
  rw [← qCast, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast,
    _root_.mul_comm (u : ZMod q), reduction, sub_self]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthAverageMonomialReading
