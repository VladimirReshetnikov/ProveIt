import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.StandardArithmetic
import IPRADerivations.Analysis.Polynomials.Horner.GaussianRationalHorner
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Standard-model reading of Gaussian rational codes

The readback interprets each represented signed numerator and positive
natural denominator in the standard natural-number model.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.StandardGaussian

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue term_subst naturalTerms naturalTerms_sound)
open StandardArithmetic
open RationalSupMetric (numeratorOf denominatorOf)
open ComplexLogarithmRemainder (code re im)
open scoped Fm

variable {k l : Nat}

noncomputable def readInteger (u : ZT k) (e : Fin k → Nat) : ℝ :=
  (termValue u.pos e : ℝ) - (termValue u.neg e : ℝ)

theorem readInteger_mul (u v : ZT k) (e : Fin k → Nat) :
    readInteger (u*v) e = readInteger u e * readInteger v e := by
  change (termValue (u.pos*v.pos+u.neg*v.neg) e : ℝ) -
    (termValue (u.pos*v.neg+u.neg*v.pos) e : ℝ) = _
  simp only [eval_add, eval_mul, Nat.cast_add, Nat.cast_mul, readInteger]
  ring

theorem readInteger_nat (t : PTm k) (e : Fin k → Nat) :
    readInteger (ZT.ofNat t) e = (termValue t e : ℝ) := by
  simp only [readInteger, ZT.ofNat, eval_zero, Nat.cast_zero, _root_.sub_zero]

private theorem readInteger_eq_model (u v : ZT k) (e : Fin k → Nat)
    (h : naturalTerms.Holds (ZT.eq u v) e) : readInteger u e = readInteger v e := by
  have h' : termValue (u.pos + v.neg) e = termValue (v.pos + u.neg) e := h
  rw [eval_add, eval_add] at h'
  have h'' : (termValue u.pos e : ℝ) + termValue v.neg e = termValue v.pos e + termValue u.neg e := by
    exact_mod_cast h'
  unfold readInteger
  linarith

theorem readInteger_eq (u v : ZT k) (e : Fin k → Nat)
    (h : ([] : List (Fm PTm k)) ⊢[PRAAx] ZT.eq u v) : readInteger u e = readInteger v e :=
  readInteger_eq_model u v e (naturalTerms_sound h e (by simp))

noncomputable def readRational (q : PTm k) (e : Fin k → Nat) : ℝ :=
  readInteger (numeratorOf q) e / (termValue (denominatorOf q) e : ℝ)

/-- Read the two exact normalized rationals in the original Gaussian code. -/
noncomputable def readGaussian (q : PTm k) (e : Fin k → Nat) : ℂ :=
  ⟨readRational (fstT q) e, readRational (sndT q) e⟩

theorem readRational_congr {q r : PTm k} (e : Fin k → Nat)
    (h : ([] : List (Fm PTm k)) ⊢[PRAAx] q ≐ r) : readRational q e = readRational r e := by
  simp only [readRational, readInteger, numeratorOf, denominatorOf]
  rw [StandardArithmetic.eval_eq e (congrFst (congrFst h)), StandardArithmetic.eval_eq e (congrSnd (congrFst h)),
    StandardArithmetic.eval_eq e (congrSucc (congrSnd h))]

theorem readGaussian_congr {q r : PTm k} (e : Fin k → Nat)
    (h : ([] : List (Fm PTm k)) ⊢[PRAAx] q ≐ r) : readGaussian q e = readGaussian r e :=
  Complex.ext (readRational_congr e (congrFst h)) (readRational_congr e (congrSnd h))

theorem read_represented_model (q : PTm k) (u : ZT k) (D : PTm k) (e : Fin k → Nat)
    (h : naturalTerms.Holds (RationalArithmetic.represents q u D) e)
    (hD : 0 < termValue D e) : readRational q e = readInteger u e / (termValue D e : ℝ) := by
  have hd : 0 < (termValue (denominatorOf q) e : ℝ) := by
    rw [denominatorOf, eval_succ]
    positivity
  have ev := readInteger_eq_model _ _ e h
  simp only [readInteger_mul, readInteger_nat] at ev
  exact (div_eq_div_iff hd.ne' (by exact_mod_cast hD.ne')).2 ev.symm

theorem read_represented (q : PTm k) (u : ZT k) (D : PTm k) (e : Fin k → Nat)
    (h : ([] : List (Fm PTm k)) ⊢[PRAAx] RationalArithmetic.represents q u D)
    (hD : 0 < termValue D e) : readRational q e = readInteger u e / (termValue D e : ℝ) :=
  read_represented_model q u D e (naturalTerms_sound h e (by simp)) hD

theorem read_code (x y : ZT k) (e : Fin k → Nat) :
    readInteger (re (code x y)) e = readInteger x e ∧ readInteger (im (code x y)) e = readInteger y e := by
  let xy := pairT (pairT x.pos x.neg) (pairT y.pos y.neg)
  have hx : ([] : List (Fm PTm k)) ⊢[PRAAx] fstT xy ≐ pairT x.pos x.neg := fst_pair _ _
  have hy : ([] : List (Fm PTm k)) ⊢[PRAAx] sndT xy ≐ pairT y.pos y.neg := snd_pair _ _
  have xr := StandardArithmetic.eval_eq e ((congrFst hx).eqTrans (fst_pair x.pos x.neg))
  have xi := StandardArithmetic.eval_eq e ((congrSnd hx).eqTrans (snd_pair x.pos x.neg))
  have yr := StandardArithmetic.eval_eq e ((congrFst hy).eqTrans (fst_pair y.pos y.neg))
  have yi := StandardArithmetic.eval_eq e ((congrSnd hy).eqTrans (snd_pair y.pos y.neg))
  change (↑(termValue (fstT (fstT xy)) e) - ↑(termValue (sndT (fstT xy)) e) = readInteger x e) ∧
    (↑(termValue (fstT (sndT xy)) e) - ↑(termValue (sndT (sndT xy)) e) = readInteger y e)
  rw [xr, xi, yr, yi]
  exact ⟨rfl, rfl⟩

theorem read_ofGaussian (x y : ZT k) (D : PTm k) (e : Fin k → Nat)
    (hd : ([] : List (Fm PTm k)) ⊢[PRAAx] le one D) :
    readGaussian (GaussianRationalHorner.ofGaussian (code x y) D) e =
      ⟨readInteger x e / (termValue D e : ℝ), readInteger y e / (termValue D e : ℝ)⟩ := by
  have h := GaussianRationalHorner.ofGaussian_represents (code x y) D hd
  have hp : 0 < termValue D e := (holds_le _ _ e).1 (naturalTerms_sound hd e (by simp))
  apply Complex.ext
  · exact (read_represented _ _ D e h.andE₁ hp).trans (by rw [(read_code x y e).1])
  · exact (read_represented _ _ D e h.andE₂ hp).trans (by rw [(read_code x y e).2])

/-- Read the indicated Gaussian representation in the standard natural-number model. -/
theorem readGaussian_represented_model (q a d : PTm k) (e : Fin k → Nat)
    (h : naturalTerms.Holds (GaussianRationalHorner.represents q a d) e)
    (hd : 0 < termValue d e) :
    readGaussian q e = ⟨readInteger (re a) e / (termValue d e : ℝ),
      readInteger (im a) e / (termValue d e : ℝ)⟩ :=
  Complex.ext (read_represented_model _ _ _ e h.1 hd) (read_represented_model _ _ _ e h.2 hd)

/-- A Gaussian code with the indicated numerator and positive denominator reads as their quotient. -/
theorem readGaussian_represented (q a d : PTm k) (e : Fin k → Nat)
    (h : ([] : List (Fm PTm k)) ⊢[PRAAx] GaussianRationalHorner.represents q a d)
    (hd : 0 < termValue d e) :
    readGaussian q e = ⟨readInteger (re a) e / (termValue d e : ℝ),
      readInteger (im a) e / (termValue d e : ℝ)⟩ :=
  readGaussian_represented_model q a d e (naturalTerms_sound h e (by simp)) hd

theorem readGaussian_subst (q : PTm k) (σ : Fin k → PTm l) (e : Fin l → Nat) :
    readGaussian (Syn.subst σ q) e = readGaussian q (fun i => termValue (σ i) e) := by
  simp only [readGaussian, readRational, readInteger, numeratorOf, denominatorOf,
    ← subst_fstT, ← subst_sndT, ← PTm.subst_succ, term_subst]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.StandardGaussian
