import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueUnitDeterminant
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Residue.DivUnique
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Mangoldt.WeightedMangoldt

/-!
# Compute the power-basis tensor by monic long division

The product of basis vectors `i` and `j` is the coefficient word
of the remainder of `X^(i+j)` modulo the supplied monic relation.
Pack the words in the same order as the residue determinant input.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMonicTensor

open_ipra exports
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr add_lt_left)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (rem_of_lt)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (pw_lt_exp)
open TerminalFiniteAlgebraEmbedding (basisProductEntry)
open TerminalRowMultiplicity (digit_rows_at subst_digitRows)
open HeckeColengthMatrixWord (matrixWord subst_matrixWord matrix_word_digit matrix_word_lt)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable product_table_coordinate_at)
open HeckeColengthSelectedDeterminant (residueWordVector)

set_option autoImplicit false
set_option maxHeartbeats 420000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The lower `d` coefficients of the monic relation are supplied
by `F`; its leading coefficient is 1. -/
def monicPowerWord (q d F i j : PTm k) : PTm k :=
  remAt q d d F (pw q (i+j)) d

@[simp] theorem subst_monicPowerWord {m : ℕ} (σ : Fin k → PTm m) (q d F i j : PTm k) :
    Syn.subst σ (monicPowerWord q d F i j) =
      monicPowerWord (Syn.subst σ q) (Syn.subst σ d) (Syn.subst σ F) (Syn.subst σ i) (Syn.subst σ j) := by
  unfold monicPowerWord
  rw [subst_remAt]
  simp only [pw, subst_ap2, PTm.subst_add]

/-- A product of two live power-basis elements has a reduced word at
exactly the original basis width. -/
theorem monic_power_word_lt (q d F i j : PTm k) (hq : Γ ⊢[PRAAx] le two q)
    (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] lt (monicPowerWord q d F i j) (pw q d) := by
  have first : Γ ⊢[PRAAx] lt (i+j) (d+j) := by
    refine lt_congr (add_comm j i) (add_comm j d) ?_
    exact add_lt_left j hi
  have exponents := lt_of_lt_of_le first (le_of_lt (add_lt_left d hj))
  exact rem_lt_low q d d F (pw q (i+j)) (le_trans le_one_two hq) (pw_lt_exp hq exponents)

private def basisProduct (q d F i j : PTm k) : PTm k :=
  residueWordVector q d (monicPowerWord q d F i j)

ipra_subst basisProduct [residueWordVector, subst_digitRows, subst_monicPowerWord]

private def tensorData (q d F : PTm k) : PTm k := pairT (pairT q d) F

ipra_subst tensorData [subst_pairT]

private def tensorBody : PTm 3 :=
  basisProduct (fstT (fstT (var 2))) (sndT (fstT (var 2))) (sndT (var 2)) (var 0) (var 1)

private theorem tensor_body_at (q d F i j : PTm k) :
    Γ ⊢[PRAAx] inst3 tensorBody i j (tensorData q d F) ≐ basisProduct q d F i j := by
  simp only [tensorBody, tensorData, inst3, subst_basisProduct, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  have qd := fst_pair (Γ := Γ) (pairT q d) F
  ipra_congr (basisProduct (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [(congrFst qd).eqTrans (fst_pair q d), (congrSnd qd).eqTrans (snd_pair q d),
      snd_pair (pairT q d) F, .eqRefl i, .eqRefl j]

/-- Generate the entire multiplication tensor from the lower
coefficient word of the single monic relation. -/
def monicProductWord (q d F : PTm k) : PTm k :=
  matrixWord tensorBody q d d (tensorData q d F)

ipra_subst monicProductWord [subst_matrixWord, subst_tensorData]

theorem monic_product_word_lt (q d F : PTm k) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] lt (monicProductWord q d F) (pw q (d*d*d)) :=
  matrix_word_lt _ _ _ _ _ hq

/-- Read the same tensor digit the existing determinant takes at
address `l + d*(j + d*i)`. -/
theorem monic_product_word_digit_at (q d F i j l : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] le one d)
    (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) (hl : Γ ⊢[PRAAx] lt l d) :
    Γ ⊢[PRAAx] digit q (monicProductWord q d F) (l + d*(j + d*i)) ≐
      digit q (monicPowerWord q d F i j) l := by
  have h := matrix_word_digit tensorBody q d d (tensorData q d F) i j l hq hd hd hi hj hl
  have hBody := (entry_congr (tensor_body_at q d F i j) (.eqRefl l)).eqTrans
    (digit_rows_at q (monicPowerWord q d F i j) hl)
  have simple : Γ ⊢[PRAAx] rem (digit q (monicPowerWord q d F i j) l) q ≐ digit q (monicPowerWord q d F i j) l :=
    rem_of_lt (Common.pos_of_one_le hq) (LeanProofs.IPRA.AnalyticNumberTheory.GRH.rem_lt _ q hq)
  exact h.eqTrans ((congrAp2 remF hBody (.eqRefl q)).eqTrans simple)

/-- For a packet using the monic relation, the exact multiplication
program consumes the corresponding coefficient of the reduced power. -/
theorem monic_product_table_at (P F i j l : PTm k) (hq : Γ ⊢[PRAAx] le one (modulus P))
    (hd : Γ ⊢[PRAAx] le one (width P))
    (hi : Γ ⊢[PRAAx] lt i (width P)) (hj : Γ ⊢[PRAAx] lt j (width P))
    (hl : Γ ⊢[PRAAx] lt l (width P)) :
    let C := monicProductWord (modulus P) (width P) F
    Γ ⊢[PRAAx] basisProductEntry (productTable P C) i j l ≐
      digit (modulus P) (monicPowerWord (modulus P) (width P) F i j) l :=
  (product_table_coordinate_at P _ i j l hi hj hl).eqTrans
    (monic_product_word_digit_at (modulus P) (width P) F i j l hq hd hi hj hl)

/-- Produce all modular products and the selected determinant from
one monic coefficient word and the raw source word in its basis. -/
def selectedRawDeterminantFromMonic (q d F S v W : PTm k) : PTm k :=
  HeckeColengthResidueUnitDeterminant.selectedRawDeterminantFromTensor q d (monicProductWord q d F) S v W

ipra_subst selectedRawDeterminantFromMonic
  [HeckeColengthResidueUnitDeterminant.subst_selectedRawDeterminantFromTensor, subst_monicProductWord]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMonicTensor
