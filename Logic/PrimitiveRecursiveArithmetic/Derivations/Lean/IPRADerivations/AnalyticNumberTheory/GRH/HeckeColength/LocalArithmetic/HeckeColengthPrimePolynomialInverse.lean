import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Residue.InverseSearch
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicWordMultiplication
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthIrreducibleSearch

/-!
# The original bounded inverse search on any nonzero prime word

Scale the input to a monic polynomial of smaller degree than the
accepted divisor. This gives a nonzero initial residue for the
original descent. Scale its computed inverse back before multiplying
by the original input word.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthPrimePolynomialInverse

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage
open HeckeColengthIrreducibleSearch (monicIrreducibleBit)
open HeckeColengthMonicWordMultiplication (reducedWordProduct reduced_word_product_assoc)

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- Run the original descent on the monic normalization and rescale
its first row to invert the input word itself. -/
def primePolynomialInverse (p N D F A : PTm k) : PTm k :=
  let e := sdeg p D A
  let G := rem (nrm p N D A) (pw p e)
  psmul p N (scl p D A) (bezU p N D F e G)

/-- The original packet's irreducibility test certifies a bounded
inverse for every bounded nonzero word in its prime basis. -/
theorem prime_polynomial_inverse_correct (p N D F A : PTm k)
    (hp : Γ ⊢[PRAAx] le two p) (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p))
    (hD : Γ ⊢[PRAAx] le one D) (hN : Γ ⊢[PRAAx] le (D+succ D+D) N)
    (hF : Γ ⊢[PRAAx] lt F (pw p D)) (irr : Γ ⊢[PRAAx] monicIrreducibleBit p D F ≐ one)
    (fit : Γ ⊢[PRAAx] lt A (pw p D)) (nonzero : Γ ⊢[PRAAx] neg (A ≐ zero)) :
    let W := primePolynomialInverse p N D F A
    Γ ⊢[PRAAx] lt W (pw p D) ⋏ (reducedWordProduct p N D F A W ≐ one) := by
  intro W
  let e := sdeg p D A
  let c := scl p D A
  let M := nrm p N D A
  let G := rem M (pw p e)
  let U := bezU p N D F e G
  have pos : Γ ⊢[PRAAx] le one p := le_trans le_one_two hp
  have prime := prime_of_test hpc
  have Dle : Γ ⊢[PRAAx] le D N := le_trans (le_trans (le_add_right D (succ D)) (le_add_right _ D)) hN
  have smaller : Γ ⊢[PRAAx] lt e D := sdeg_lt hp prime Dle fit nonzero
  have widthBound : Γ ⊢[PRAAx] le (D+succ D+succ e) N :=
    le_trans (Common.add_le_add (le_refl (D+succ D)) smaller) hN
  have mf : Γ ⊢[PRAAx] M ≐ fullWord p e G := nrm_full hp prime Dle fit nonzero
  have mFit : Γ ⊢[PRAAx] lt M (pw p D) :=
    lt_of_lt_of_le (nrm_lt hp prime Dle fit nonzero) (pw_le_pw_exp pos smaller)
  have composite : Γ ⊢[PRAAx] lt (fullWord p e G) (pw p N) :=
    lt_congr mf (.eqRefl _) (lt_of_lt_of_le mFit (pw_le_pw_exp pos Dle))
  have mNonzero : Γ ⊢[PRAAx] neg (M ≐ zero) := by
    refine .impI ?_
    have z : (M ≐ zero) :: Γ ⊢[PRAAx] coef p M e ≐ zero :=
      (coef_congr (.eqRefl p) Prf.hyp0 (.eqRefl e)).eqTrans (coef_zero_word pos.wk e)
    exact succ_ne_zero' _ ((nrm_top hp prime Dle fit nonzero).wk.eqSymm.eqTrans z)
  have start : Γ ⊢[PRAAx] resA p N D F e G one ≐ M :=
    (rmod_congr_arg ((pmul_one_left p N (fullWord p e G) hp composite).eqTrans mf.eqSymm)).eqTrans
      (rmod_low hp hF Dle mFit)
  have initial : Γ ⊢[PRAAx] neg (resA p N D F e G one ≐ zero) :=
    .impI (mNonzero.wk.impE (start.wk.eqSymm.eqTrans Prf.hyp0))
  have accepted : Γ ⊢[PRAAx] le one (app PacketPolynomial.irred (three p D F)) :=
    le_congr (.eqRefl one) irr.eqSymm (le_refl one)
  have inverse := residue_inverse_of_initial_residue hp hpc hF (rem_pw_lt pos) widthBound hD accepted initial
  have scale : Γ ⊢[PRAAx] pmul p N A W ≐ pmul p N U (fullWord p e G) := by
    have left : Γ ⊢[PRAAx] pmul p N A W ≐ psmul p N c (pmul p N U A) :=
      (pmul_comm p N A W pos).eqTrans (pmul_psmul_left p N pos c U A)
    have right : Γ ⊢[PRAAx] pmul p N U (fullWord p e G) ≐ psmul p N c (pmul p N U A) :=
      (four_congr mulProg (.eqRefl p) (.eqRefl N) (.eqRefl U) mf.eqSymm).eqTrans
        ((pmul_comm p N U M pos).eqTrans ((pmul_psmul_left p N pos c A U).eqTrans
          (four_congr smulProg (.eqRefl p) (.eqRefl N) (.eqRefl c) (pmul_comm p N A U pos))))
    exact left.eqTrans right.eqSymm
  exact .andI (psmul_low pos inverse.andE₁ Dle) ((rmod_congr_arg scale).eqTrans inverse.andE₂)

/-- The finite polynomial product by a word with a certified inverse
cancels inside the common working width. -/
theorem reduced_word_product_cancel (p N D F A U X Y : PTm k)
    (hp : Γ ⊢[PRAAx] le two p) (hF : Γ ⊢[PRAAx] lt F (pw p D)) (hN : Γ ⊢[PRAAx] le (D+D+D) N)
    (hA : Γ ⊢[PRAAx] lt A (pw p D)) (hU : Γ ⊢[PRAAx] lt U (pw p D))
    (hX : Γ ⊢[PRAAx] lt X (pw p D)) (hY : Γ ⊢[PRAAx] lt Y (pw p D))
    (inverse : Γ ⊢[PRAAx] reducedWordProduct p N D F A U ≐ one)
    (same : Γ ⊢[PRAAx] reducedWordProduct p N D F A X ≐ reducedWordProduct p N D F A Y) :
    Γ ⊢[PRAAx] X ≐ Y := by
  let mul := reducedWordProduct p N D F
  have pos : Γ ⊢[PRAAx] le one p := le_trans le_one_two hp
  have Dle : Γ ⊢[PRAAx] le D N := le_trans (le_trans (le_add_right D D) (le_add_right _ D)) hN
  have inverse' : Γ ⊢[PRAAx] mul U A ≐ one :=
    (rmod_congr_arg (pmul_comm p N U A pos)).eqTrans inverse
  have unit (B : PTm k) (fit : Γ ⊢[PRAAx] lt B (pw p D)) : Γ ⊢[PRAAx] mul U (mul A B) ≐ B :=
    (reduced_word_product_assoc p N D F U A B hp hF hN hU hA fit).eqSymm.eqTrans
      ((rmod_congr_arg (four_congr mulProg (.eqRefl p) (.eqRefl N) inverse' (.eqRefl B))).eqTrans
        ((rmod_congr_arg (pmul_one_left p N B hp (lt_of_lt_of_le fit (pw_le_pw_exp pos Dle)))).eqTrans
          (rmod_low hp hF Dle fit)))
  exact (unit X hX).eqSymm.eqTrans
    ((rmod_congr_arg (four_congr mulProg (.eqRefl p) (.eqRefl N) (.eqRefl U) same)).eqTrans (unit Y hY))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthPrimePolynomialInverse
