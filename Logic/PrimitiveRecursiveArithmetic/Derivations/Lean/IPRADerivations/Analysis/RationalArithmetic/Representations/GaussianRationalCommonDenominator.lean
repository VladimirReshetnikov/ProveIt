import IPRADerivations.Analysis.RationalArithmetic.Distances.GaussianRationalMetric
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.GaussianRationalFiniteProduct

/-!
# Common denominators of finite Gaussian rational operations

Each scalar component denominator divides the common positive scale.
The quotient computes an integer numerator over that scale. Addition
keeps the scale and multiplication multiplies the scales.
-/

namespace LeanProofs.IPRA.Analysis.GaussianRationalCommonDenominator

open_ipra exports
open GaussianRationalHorner
  (canonical qzero qadd qmul represents represents_congr scalar_rescale scalar_congr
    qadd_represents qmul_represents qadd_canonical qmul_canonical zero_represents)
open GaussianRationalMetric (qnegative qnegative_canonical qnegative_represents)
open GaussianRationalSyntheticDivision (qone qone_canonical qzero_canonical)
open GaussianRationalReciprocal (qone_represents_scaled)
open GaussianRationalL1 (rawDen)
open GaussianRootAlgebra (equal_refl)
open RationalNormalForm (wellFormed normalize_well_formed)
open RationalIntegerNormalization
  (normalize normalize_preserves_value normalize_denominator reduced_denominator_identity positive_form)
open RationalSupMetric (numeratorOf denominatorOf subst_denominatorOf)
open ComplexLogarithmRemainder (code eval_re_code eval_im_code)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq' eq_of_dvd' dvd_le')
open GaussianRationalFiniteProduct (qprod subst_qprod product_zero product_succ)
open GaussianTranslatedNonconstant (recode)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Both scalar denominators divide the same numerical scale. -/
def hasDen (q E : PTm n) : Fm PTm n :=
  dvd (denominatorOf (fstT q)) E ⋏ dvd (denominatorOf (sndT q)) E

ipra_subst hasDen

private def scaledNumerator (c E : PTm n) : ZT n :=
  numeratorOf c * ZT.ofNat (quo E (denominatorOf c))

/-- The integer Gaussian numerator computed at the common denominator. -/
def commonNumerator (q E : PTm n) : PTm n :=
  code (scaledNumerator (fstT q) E) (scaledNumerator (sndT q) E)

private theorem scalar_representation (c E : PTm n) (h : Γ ⊢[PRAAx] dvd (denominatorOf c) E) :
    Γ ⊢[PRAAx] RationalArithmetic.represents c (scaledNumerator c E) E := by
  have p := positive_form (RationalArgmin.denominator_positive (Γ := Γ) c)
  exact scalar_congr (.eqRefl _) (.eqRefl _) (eq_of_dvd' p h).eqSymm
    (scalar_rescale c (numeratorOf c) (denominatorOf c) (quo E (denominatorOf c)) (.eqRefl _))

/-- The cleared numerator reads the original value, including unreduced inputs. -/
theorem represents_at (q E : PTm n) (h : Γ ⊢[PRAAx] hasDen q E) :
    Γ ⊢[PRAAx] represents q (commonNumerator q E) E :=
  .andI
    (scalar_congr (.eqRefl _) (ZT.derive (eval_re_code _ _).symm) (.eqRefl _)
      (scalar_representation _ _ h.andE₁))
    (scalar_congr (.eqRefl _) (ZT.derive (eval_im_code _ _).symm) (.eqRefl _)
      (scalar_representation _ _ h.andE₂))

private theorem scalar_den_of_representation (c E : PTm n) (a : ZT n)
    (hc : Γ ⊢[PRAAx] wellFormed c) (hE : Γ ⊢[PRAAx] le one E)
    (h : Γ ⊢[PRAAx] RationalArithmetic.represents c a E) : Γ ⊢[PRAAx] dvd (denominatorOf c) E := by
  have e := RationalFiniteSum.canonical_equal c (normalize a E) a a E E hc (normalize_well_formed _ _ hE)
    h (normalize_preserves_value _ _ hE) hE hE (.eqRefl _)
  have red : Γ ⊢[PRAAx] denominatorOf c ≐ RationalIntegerNormalization.reducedDenominator a E :=
    (congrSucc (congrSnd e)).eqTrans (normalize_denominator a E hE)
  exact dvd_of_eq' (positive_form (RationalArgmin.denominator_positive c))
    ((reduced_denominator_identity a E hE).eqTrans ((mul_comm _ _).eqTrans (congrMul red.eqSymm (.eqRefl _))))

/-- The canonical code has reduced component denominators dividing any positive represented scale. -/
theorem has_den_of_representation (q a E : PTm n) (hq : Γ ⊢[PRAAx] canonical q)
    (hE : Γ ⊢[PRAAx] le one E) (h : Γ ⊢[PRAAx] represents q a E) :
    Γ ⊢[PRAAx] hasDen q E :=
  .andI (scalar_den_of_representation _ _ _ hq.andE₂.andE₁ hE h.andE₁)
    (scalar_den_of_representation _ _ _ hq.andE₂.andE₂ hE h.andE₂)

theorem has_den_congr {q r E F : PTm n} (hq : Γ ⊢[PRAAx] q ≐ r) (hE : Γ ⊢[PRAAx] E ≐ F)
    (h : Γ ⊢[PRAAx] hasDen q E) : Γ ⊢[PRAAx] hasDen r F :=
  .andI (dvd_congr hE (dvd_congr_left (congrSucc (congrSnd (congrFst hq))) h.andE₁))
    (dvd_congr hE (dvd_congr_left (congrSucc (congrSnd (congrSnd hq))) h.andE₂))

theorem qzero_has_den (E : PTm n) (hE : Γ ⊢[PRAAx] le one E) : Γ ⊢[PRAAx] hasDen qzero E :=
  has_den_of_representation _ _ _ qzero_canonical hE (zero_represents _)

theorem qone_has_den_one : Γ ⊢[PRAAx] hasDen (qone : PTm n) one :=
  has_den_of_representation _ _ _ qone_canonical (le_refl _) (qone_represents_scaled one)

theorem qnegative_has_den (q E : PTm n) (hE : Γ ⊢[PRAAx] le one E) (h : Γ ⊢[PRAAx] hasDen q E) :
    Γ ⊢[PRAAx] hasDen (qnegative q) E :=
  has_den_of_representation _ _ _ (qnegative_canonical _) hE
    (qnegative_represents _ _ _ (represents_at _ _ h))

theorem qadd_has_den (q r E : PTm n) (hE : Γ ⊢[PRAAx] le one E)
    (hq : Γ ⊢[PRAAx] hasDen q E) (hr : Γ ⊢[PRAAx] hasDen r E) : Γ ⊢[PRAAx] hasDen (qadd q r) E :=
  has_den_of_representation _ _ _ (qadd_canonical _ _) hE
    (qadd_represents _ _ _ _ _ hE (represents_at _ _ hq) (represents_at _ _ hr))

theorem qmul_has_den (q r E F : PTm n) (hE : Γ ⊢[PRAAx] le one E) (hF : Γ ⊢[PRAAx] le one F)
    (hq : Γ ⊢[PRAAx] hasDen q E) (hr : Γ ⊢[PRAAx] hasDen r F) : Γ ⊢[PRAAx] hasDen (qmul q r) (E*F) :=
  has_den_of_representation _ _ _ (qmul_canonical _ _) (Common.one_le_mul E F hE hF)
    (qmul_represents _ _ _ _ _ _ hE hF (represents_at _ _ hq) (represents_at _ _ hr))

theorem recode_has_den (q E : PTm n) (hE : Γ ⊢[PRAAx] le one E) (h : Γ ⊢[PRAAx] hasDen q E) :
    Γ ⊢[PRAAx] hasDen (recode q) E :=
  qadd_has_den _ _ _ hE (qzero_has_den E hE) h

/-- The product of the two reduced denominators is bounded by the square of the common scale. -/
theorem raw_den_le_square (q E : PTm n) (hE : Γ ⊢[PRAAx] le one E) (h : Γ ⊢[PRAAx] hasDen q E) :
    Γ ⊢[PRAAx] le (rawDen q) (E*E) :=
  Common.mul_le_mul
    (dvd_le' (positive_form (RationalArgmin.denominator_positive _)) h.andE₁ (positive_form hE))
    (dvd_le' (positive_form (RationalArgmin.denominator_positive _)) h.andE₂ (positive_form hE))

/-- Each entry up to the finite horizon reads on the specified common scale. -/
def termsHaveDen (t : PTm 2) (N x E : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶ hasDen (inst2 t (var 0) (Syn.shift x)) (Syn.shift E))

ipra_subst termsHaveDen [subst_hasDen, Syn.subst_shift, Syn.shift_subst]

private theorem term_has_den_at (t : PTm 2) {N x E i : PTm n}
    (h : Γ ⊢[PRAAx] termsHaveDen t N x E) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] hasDen (inst2 t i x) E := by
  have e : Γ ⊢[PRAAx] lt i N ⟶ hasDen (inst2 t i x) E := by
    ipra_simpa_inst [Fm.subst_imp, subst_lt, subst_hasDen, subst_inst2] using h.allE i
  exact .impE e hi

/-- The actual finite sum retains the original common denominator scale. -/
theorem sum_has_den (t : PTm 2) (N x E : PTm n) (hE : Γ ⊢[PRAAx] le one E)
    (h : Γ ⊢[PRAAx] termsHaveDen t N x E) : Γ ⊢[PRAAx] hasDen (GaussianRationalFiniteSum.sum t N x) E := by
  let invariant := hasDen (GaussianRationalFiniteSum.sum t (var 0) (Syn.shift x)) (Syn.shift E)
  have shifted : Γ.map Fm.shift ⊢[PRAAx] termsHaveDen t (Syn.shift N) (Syn.shift x) (Syn.shift E) := by
    simpa only [Fm.shift, subst_termsHaveDen, Syn.shift] using h.shift
  suffices result : Γ ⊢[PRAAx] invariant.subst (Syn.inst N) by simpa [invariant] using result
  refine qfIndAtMost (le_refl N) (by trivial) ?_ ?_
  · simpa [invariant] using has_den_congr (GaussianRationalFiniteSum.sum_zero t x).eqSymm (.eqRefl _) (qzero_has_den E hE)
  · simp [invariant]
    refine .impI (has_den_congr (GaussianRationalFiniteSum.sum_succ t _ _).eqSymm (.eqRefl _) ?_)
    exact qadd_has_den _ _ _ (Order.shift_one_le hE).wk.wk Prf.hyp1 (term_has_den_at t shifted.wk.wk Prf.hyp0)

/-- The actual finite product acquires one factor of the common denominator per entry. -/
theorem product_has_den (t : PTm 2) (N x E : PTm n) (hE : Γ ⊢[PRAAx] le one E)
    (h : Γ ⊢[PRAAx] termsHaveDen t N x E) : Γ ⊢[PRAAx] hasDen (qprod t N x) (pw E N) := by
  let invariant := hasDen (qprod t (var 0) (Syn.shift x)) (pw (Syn.shift E) (var 0))
  have shifted : Γ.map Fm.shift ⊢[PRAAx] termsHaveDen t (Syn.shift N) (Syn.shift x) (Syn.shift E) := by
    simpa only [Fm.shift, subst_termsHaveDen, Syn.shift] using h.shift
  suffices result : Γ ⊢[PRAAx] invariant.subst (Syn.inst N) by simpa [invariant, pw, subst_ap2] using result
  refine qfIndAtMost (le_refl N) (by trivial) ?_ ?_
  · simpa [invariant, pw, subst_ap2] using
      has_den_congr (product_zero t x).eqSymm (pw_zero E).eqSymm qone_has_den_one
  · simp [invariant, pw, subst_ap2]
    refine .impI (has_den_congr (product_succ t _ _).eqSymm (pw_succ _ _).eqSymm ?_)
    have hp := Order.shift_one_le hE
    exact qmul_has_den _ _ _ _ (pw_one_le hp.wk.wk _) hp.wk.wk Prf.hyp1 (term_has_den_at t shifted.wk.wk Prf.hyp0)

end LeanProofs.IPRA.Analysis.GaussianRationalCommonDenominator
