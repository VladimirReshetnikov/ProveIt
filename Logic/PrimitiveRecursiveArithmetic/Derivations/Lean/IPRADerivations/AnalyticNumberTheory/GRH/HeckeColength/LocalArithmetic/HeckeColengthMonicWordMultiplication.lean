import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicTensor
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Polynomials.LinearRoots

/-!
# Monic polynomial products at a shared working width

The residue map allows either factor to be reduced before a product,
provided the original multiplication fits at the working width.
For three width-`D` inputs, width `3D` suffices. Widening the
division leaves the original power-basis coefficients unchanged.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMonicWordMultiplication

open_ipra exports
open LeanProofs.IPRA.Foundations.SequenceComposition (add_lt_left)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (pw_lt_exp)
open HeckeColengthMonicTensor (monicPowerWord monicProductWord monic_product_table_at)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open TerminalFiniteAlgebraEmbedding (basisProductEntry)
open LeanProofs.IPRA.Foundations.RuntimeAdjacentPermutationSwap (digit_congr)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)

set_option autoImplicit false
set_option maxHeartbeats 460000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- Multiply two polynomial words at the given working width and
reduce by the same monic divisor as the residue tensor. -/
abbrev reducedWordProduct (q N D F A B : PTm k) : PTm k := rmod q N D F (pmul q N A B)

/-- The reduced word multiplication stays within the basis width. -/
theorem reduced_word_product_lt (q N D F A B : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hDN : Γ ⊢[PRAAx] le D N) :
    Γ ⊢[PRAAx] lt (reducedWordProduct q N D F A B) (pw q D) :=
  rmod_lt hq hF hDN _ (pmul_lt _ _ _ _ (le_trans le_one_two hq))

/-- Reducing the two intermediate products at a common sufficient
width gives the same word, in either order of association. -/
theorem reduced_word_product_assoc (q N D F A B C : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hN : Γ ⊢[PRAAx] le (D + D + D) N)
    (hA : Γ ⊢[PRAAx] lt A (pw q D)) (hB : Γ ⊢[PRAAx] lt B (pw q D))
    (hC : Γ ⊢[PRAAx] lt C (pw q D)) :
    Γ ⊢[PRAAx] reducedWordProduct q N D F (reducedWordProduct q N D F A B) C ≐
      reducedWordProduct q N D F A (reducedWordProduct q N D F B C) := by
  let AB := pmul q N A B
  let BC := pmul q N B C
  have hp := le_trans le_one_two hq
  have hDD := le_trans (le_add_right (D + D) D) hN
  have hDN := le_trans (le_add_right D D) hDD
  have hAB : Γ ⊢[PRAAx] lt AB (pw q (D + D)) := pmul_low hp hA hB hDD
  have hBC : Γ ⊢[PRAAx] lt BC (pw q (D + D)) := pmul_low hp hB hC hDD
  have lhs := (red_mul hq hF hDN hAB hC hN).eqSymm
  have rhs := (rmod_congr_arg (pmul_comm q N A BC hp)).eqTrans
    ((red_mul hq hF hDN hBC hA hN).eqTrans
      (rmod_congr_arg (pmul_comm q N (rmod q N D F BC) A hp)))
  exact lhs.eqTrans ((rmod_congr_arg (pmul_assoc q N A B C hp)).eqTrans rhs)

private theorem pmul_widen (q N M A B : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hNM : Γ ⊢[PRAAx] le N M)
    (hSmall : Γ ⊢[PRAAx] lt (pmul q M A B) (pw q N)) :
    Γ ⊢[PRAAx] pmul q N A B ≐ pmul q M A B := by
  refine word_ext hq (pmul_lt _ _ _ _ hq) hSmall ?_
  simp only [shf_pmul]
  let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
  have hq' : Δ ⊢[PRAAx] le one (Syn.shift q) := (Order.shift_one_le hq).wk
  have hl : Δ ⊢[PRAAx] lt (var 0) (Syn.shift N) := Prf.hyp0
  have hi := lt_of_lt_of_le hl (Order.shift_le hNM).wk
  exact (pmul_coef _ _ _ _ hq' hl).eqTrans (pmul_coef _ _ _ _ hq' hi).eqSymm

private theorem padd_widen (q N M A B : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hNM : Γ ⊢[PRAAx] le N M)
    (hA : Γ ⊢[PRAAx] lt A (pw q N)) (hB : Γ ⊢[PRAAx] lt B (pw q N)) :
    Γ ⊢[PRAAx] padd q N A B ≐ padd q M A B := by
  refine word_ext hq (padd_lt _ _ _ _ hq) (padd_low hq hA hB hNM) ?_
  simp only [shf_padd]
  let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
  have hq' : Δ ⊢[PRAAx] le one (Syn.shift q) := (Order.shift_one_le hq).wk
  have hl : Δ ⊢[PRAAx] lt (var 0) (Syn.shift N) := Prf.hyp0
  have hi := lt_of_lt_of_le hl (Order.shift_le hNM).wk
  exact (padd_coef _ _ _ _ hq' hl).eqTrans (padd_coef _ _ _ _ hq' hi).eqSymm

/-- Widening polynomial division preserves the remainder when the
literal input already fits at the smaller width. -/
theorem monic_remainder_widen (q D F N M A : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hDN : Γ ⊢[PRAAx] le D N) (hNM : Γ ⊢[PRAAx] le N M)
    (hA : Γ ⊢[PRAAx] lt A (pw q N)) :
    Γ ⊢[PRAAx] rmod q M D F A ≐ rmod q N D F A := by
  let Q := qmod q N D F A
  let R := rmod q N D F A
  let G := fullWord q D F
  have hp := le_trans le_one_two hq
  have hDM := le_trans hDN hNM
  have hQ : Γ ⊢[PRAAx] lt Q (pw q (monus N D)) := qmod_lt hq hF hDN A
  have hR : Γ ⊢[PRAAx] lt R (pw q D) := rmod_lt hq hF hDN A hA
  have qWidth : Γ ⊢[PRAAx] M ≐ D + (monus N D + monus M N) :=
    (eq_add_of_le hNM).eqTrans
      ((congrAdd (width_eq hDN).eqSymm (.eqRefl _)).eqTrans (add_assoc _ _ _))
  have qFits : Γ ⊢[PRAAx] le (monus N D) (monus M D) :=
    le_congr (.eqRefl _) (Common.monus_of_eq qWidth).eqSymm (le_add_right _ _)
  have prodWidth : Γ ⊢[PRAAx] monus N D + succ D ≐ succ N :=
    (add_succ _ _).eqTrans (congrSucc ((add_comm (monus N D) D).eqTrans (width_eq hDN)))
  have hProd : Γ ⊢[PRAAx] lt (pmul q M Q G) (pw q N) :=
    pmul_low_of_le_succ hp hQ (full_lt hq hF) (le_congr prodWidth.eqSymm (.eqRefl _) (le_refl _)) hNM
  have sameProd := pmul_widen q N M Q G hp hNM hProd
  have rFits := lt_of_lt_of_le hR (pw_le_pw_exp hp hDN)
  have sameSum := padd_widen q N M R (pmul q M Q G) hp hNM rFits hProd
  have split : Γ ⊢[PRAAx] padd q M R (pmul q M Q G) ≐ A := sameSum.eqSymm.eqTrans
    ((four_congr addProg (.eqRefl _) (.eqRefl _) (.eqRefl _) sameProd.eqSymm).eqTrans
      (msplit hq hF hDN A hA))
  exact rmod_eq_of_split hq hF hDM (lt_of_lt_of_le hA (pw_le_pw_exp hp hNM))
    (lt_of_lt_of_le hQ (pw_le_pw_exp hp qFits)) hR split

private theorem xw_eq_power (q j : PTm k) : Γ ⊢[PRAAx] xw q j ≐ pw q j := by
  unfold xw fullWord LeanProofs.IPRA.Foundations.RuntimeWordAppend.append
  ipra_ring

private theorem power_product_at_width (q N i j : PTm k) (hq : Γ ⊢[PRAAx] le two q)
    (hN : Γ ⊢[PRAAx] le (succ (i+j)) N) :
    Γ ⊢[PRAAx] pmul q N (pw q i) (pw q j) ≐ pw q (i+j) :=
  (four_congr mulProg (.eqRefl q) (.eqRefl N) (xw_eq_power q i).eqSymm (xw_eq_power q j).eqSymm).eqTrans
    ((xw_mul_word hq hN).eqTrans (xw_eq_power q (i+j)))

/-- The word operation at any sufficiently wide working width has
the same basis products as the original monic power-word program. -/
theorem reduced_word_product_basis (q N D F i j : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hN : Γ ⊢[PRAAx] le (D+D) N)
    (hi : Γ ⊢[PRAAx] lt i D) (hj : Γ ⊢[PRAAx] lt j D) :
    Γ ⊢[PRAAx] reducedWordProduct q N D F (pw q i) (pw q j) ≐ monicPowerWord q D F i j := by
  have first := lt_congr (add_comm j i) (add_comm j D) (add_lt_left j hi)
  have fits := lt_of_lt_of_le first (le_of_lt (add_lt_left D hj))
  have sameWidth : Γ ⊢[PRAAx] monus (D+D) D ≐ D :=
    Common.monus_of_eq (.eqRefl (D+D))
  exact (rmod_congr_arg (power_product_at_width q N i j hq (le_trans fits hN))).eqTrans
    ((monic_remainder_widen q D F (D+D) N (pw q (i+j)) hq hF (le_add_right D D) hN
      (pw_lt_exp hq fits)).eqTrans
      (remAt_congr (.eqRefl q) (.eqRefl D) sameWidth (.eqRefl F) (.eqRefl _) sameWidth))

/-- Each literal tensor entry is the corresponding coefficient of
the shared-width reduced word product on its two basis powers. -/
theorem monic_tensor_reduced_word_at (P N F i j l : PTm k)
    (hq : Γ ⊢[PRAAx] le two (modulus P)) (hD : Γ ⊢[PRAAx] le one (width P))
    (hF : Γ ⊢[PRAAx] lt F (pw (modulus P) (width P)))
    (hN : Γ ⊢[PRAAx] le (width P + width P) N)
    (hi : Γ ⊢[PRAAx] lt i (width P)) (hj : Γ ⊢[PRAAx] lt j (width P))
    (hl : Γ ⊢[PRAAx] lt l (width P)) :
    let q := modulus P
    let D := width P
    let T := productTable P (monicProductWord q D F)
    Γ ⊢[PRAAx] basisProductEntry T i j l ≐
      digit q (reducedWordProduct q N D F (pw q i) (pw q j)) l :=
  (monic_product_table_at P F i j l (le_trans le_one_two hq) hD hi hj hl).eqTrans
    (digit_congr (.eqRefl (modulus P))
      (reduced_word_product_basis (modulus P) N (width P) F i j hq hF hN hi hj).eqSymm
      (.eqRefl l))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMonicWordMultiplication
