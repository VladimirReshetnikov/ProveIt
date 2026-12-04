import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.StandardEuclideanReading
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quadratic.QuadraticCharacter
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Gaussian.StandardGaussianFiniteFolds
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Gaussian.StandardGaussianDistance
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.DirichletCharacter.Basic

/-!
# The standard Dirichlet character of the literal quadratic evaluator

The bounded square search and the unit test in the two compiled bits
are read exactly. Their signed difference is the quadratic character of
the prime field, embedded in the Gaussian coefficient model.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuadraticCharacterReading

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA
  (termValue naturalTerms naturalTerms_sound)
open LeanProofs.IPRA.DiophantineNumberTheory.GaussLemma (rb)
open LeanProofs.IPRA.DiophantineNumberTheory.PairProduct (sqB sq_search_witness sq_search_no_root)
open LeanProofs.IPRA.Foundations.BoundedReflection (ex_cases wit)
open StandardArithmetic (eval_eq eval_eq_single eval_rem eval_mul eval_monus eval_inst2 holds_lt)
open StandardEuclideanReading (eval_eqb eval_gcd)
open StandardGaussianFiniteFolds (eval_numeral)
open StandardGaussianDistance (readGaussianInteger)
open StandardGaussian (readInteger)
open ComplexLogarithmRemainder (code re im)

variable {k : ℕ}

private theorem rb_value_cases (p a : PTm k) (e : Fin k → ℕ) :
    termValue (rb p a) e = 0 ∨ termValue (rb p a) e = 1 :=
  naturalTerms_sound (ex_cases (Γ := []) sqB p (pairT p a)) e (by simp)

/-- The actual square-search term detects an ordinary modular square. -/
theorem eval_rb_eq_one_iff (p a : PTm k) (e : Fin k → ℕ) (hp : 0 < termValue p e) :
    termValue (rb p a) e = 1 ↔
      ∃ x < termValue p e, x*x % termValue p e = termValue a e % termValue p e := by
  constructor
  · intro h
    have hsem : naturalTerms.Holds (rb p a ≐ one) e := h
    have hh := naturalTerms_sound (sq_search_witness (Γ := [rb p a ≐ one]) Prf.hyp0) e (by simpa)
    let w := wit sqB p (pairT p a)
    have hlt : termValue w e < termValue p e := (holds_lt w p e).1 hh.1
    have he : termValue (rem (w*w) p) e = termValue (rem a p) e := hh.2
    rw [eval_rem _ _ _ hp,eval_rem _ _ _ hp,eval_mul] at he
    exact ⟨termValue w e,hlt,he⟩
  · rintro ⟨x,hx,he⟩
    rcases rb_value_cases p a e with hzero | h
    · let W : PTm k := num x
      let Γ : List (Fm PTm k) := [rb p a ≐ zero,lt W p]
      have hLt : naturalTerms.Holds (lt W p) e := (holds_lt W p e).2 (by simpa [W,eval_numeral] using hx)
      have hZero : naturalTerms.Holds (rb p a ≐ zero) e := hzero
      have hobj : Γ ⊢[PRAAx] neg (rem (W*W) p ≐ rem a p) :=
        sq_search_no_root (p := p) (a := a) (x := W) Prf.hyp0 Prf.hyp0.wk
      have hne := naturalTerms_sound hobj e (by simp [Γ,hLt,hZero])
      change termValue (rem (W*W) p) e ≠ termValue (rem a p) e at hne
      rw [eval_rem _ _ _ hp,eval_rem _ _ _ hp,eval_mul] at hne
      exact (hne (by simpa [W,eval_numeral] using he)).elim
    · exact h

private theorem exists_mod_square_iff (p x : ℕ) [NeZero p] :
    (∃ a < p, a*a % p = x % p) ↔ IsSquare (x : ZMod p) := by
  constructor
  · rintro ⟨a,_,h⟩
    refine ⟨(a : ZMod p),?_⟩
    apply ZMod.val_injective p
    rw [← Nat.cast_mul,ZMod.val_natCast,ZMod.val_natCast]
    exact h.symm
  · rintro ⟨a,ha⟩
    refine ⟨a.val,ZMod.val_lt a,?_⟩
    have h : ((a.val*a.val : ℕ) : ZMod p) = (x : ZMod p) := by
      rw [Nat.cast_mul,ZMod.natCast_zmod_val]
      exact ha.symm
    simpa only [ZMod.val_natCast] using congrArg ZMod.val h

/-- The genuine quadratic Dirichlet character of a prime field, with
integer values included in the complex field. -/
noncomputable def character (p : ℕ) (hp : Nat.Prime p) : DirichletCharacter ℂ p := by
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  exact (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

theorem character_ne_principal (p : ℕ) (hp : Nat.Prime p) (hp₂ : p ≠ 2) :
    character p hp ≠ 1 := by
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  have hc : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  obtain ⟨a,ha⟩ := quadraticChar_exists_neg_one' hc
  intro h
  have hh := congrArg (fun χ : DirichletCharacter ℂ p => χ a) h
  rw [MulChar.one_apply a.isUnit] at hh
  change ((quadraticChar (ZMod p) a : ℤ) : ℂ) = 1 at hh
  rw [ha] at hh
  norm_num at hh

/-- The literal signed quadratic parts agree with the standard character
at every natural input. The vanishing unit bit includes multiples of the modulus. -/
theorem read_signed (p a : PTm k) (e : Fin k → ℕ) (hp : Nat.Prime (termValue p e)) :
    (termValue (inst2 quadP a p) e : ℂ) - (termValue (inst2 quadM a p) e : ℂ) =
      character (termValue p e) hp (termValue a e : ℕ) := by
  let q := termValue p e
  let x := termValue a e
  letI : Fact (Nat.Prime q) := ⟨hp⟩
  letI : NeZero q := ⟨hp.ne_zero⟩
  have hb : termValue (rb p a) e = 1 ↔ IsSquare (x : ZMod q) :=
    (eval_rb_eq_one_iff p a e hp.pos).trans (exists_mod_square_iff q x)
  rw [inst2_quadP,inst2_quadM,eval_mul,eval_mul,eval_monus (succ zero) (rb p a) e,eval_eqb,eval_gcd _ _ _ hp.pos]
  change (((if Nat.gcd x q = 1 then 1 else 0)*termValue (rb p a) e : ℕ) : ℂ) -
    (((if Nat.gcd x q = 1 then 1 else 0)*(1-termValue (rb p a) e) : ℕ) : ℂ) =
      ((quadraticChar (ZMod q) (x : ZMod q) : ℤ) : ℂ)
  have hunit : Nat.gcd x q = 1 ↔ (x : ZMod q) ≠ 0 := by
    rw [Nat.gcd_comm]
    change Nat.Coprime q x ↔ _
    rw [hp.coprime_iff_not_dvd,← ZMod.natCast_eq_zero_iff]
  by_cases hz : (x : ZMod q) = 0
  · rw [if_neg (mt hunit.1 (not_not_intro hz)),hz,quadraticChar_zero]
    simp
  · rw [if_pos (hunit.2 hz)]
    by_cases hs : IsSquare (x : ZMod q)
    · rw [hb.2 hs,(quadraticChar_one_iff_isSquare hz).2 hs]
      norm_num
    · have hzero : termValue (rb p a) e = 0 :=
        (rb_value_cases p a e).resolve_right (fun h => hs (hb.1 h))
      rw [hzero,quadraticChar_neg_one_iff_not_isSquare.2 hs]
      norm_num

/-- The Gaussian-integer input for the quadratic Taylor summands. -/
def classCode (p a : PTm k) : PTm k :=
  code ⟨inst2 quadP a p,inst2 quadM a p⟩ (ZT.ofNat zero)

ipra_subst classCode [ComplexLogarithmRemainder.subst_code, ZT.subst, ZT.ofNat, subst_inst2]

theorem read_classCode (p a : PTm k) (e : Fin k → ℕ) (hp : Nat.Prime (termValue p e)) :
    readGaussianInteger (classCode p a) e = character (termValue p e) hp (termValue a e : ℕ) := by
  have hcode := StandardGaussian.read_code (⟨inst2 quadP a p,inst2 quadM a p⟩ : ZT k)
    (ZT.ofNat zero) e
  have h := read_signed p a e hp
  apply Complex.ext
  · change readInteger (re (classCode p a)) e = _
    rw [classCode,hcode.1]
    simpa [readInteger] using congrArg Complex.re h
  · change readInteger (im (classCode p a)) e = _
    rw [classCode,hcode.2]
    simpa [readInteger,ZT.ofNat] using congrArg Complex.im h

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuadraticCharacterReading
