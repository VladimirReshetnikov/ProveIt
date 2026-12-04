import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueFoldDeletion
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueDeterminant
import IPRADerivations.Analysis.LinearAlgebra.Determinants.Expansions.GaussianScalarDeterminantLastRowGrouping
import IPRADerivations.Analysis.LinearAlgebra.Determinants.Expansions.GaussianScalarDeterminantLastRowProduct

/-!
# The retained residue products of a last-row minor

The same retained word codec is used for the residue and scalar
determinants. A block fixes the column paired with the last row.
The surviving factor indices read the actual ordered smaller table.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueMinorProducts

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminant (wordCode)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.GaussianScalarDeterminantLastRowGrouping (grouped_word)
open LeanProofs.IPRA.Analysis.GaussianScalarDeterminantLastRowProduct
  (minorTable subst_minorTable minor_lookup cell_congr)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (count digit digit_bound)
open LeanProofs.IPRA.Foundations.RuntimePermutationPacking (unpackRank)
open LeanProofs.IPRA.Foundations.RuntimePermutationDeletion (slot subst_slot slot_bound)
open LeanProofs.IPRA.Foundations.RuntimePermutationInsertion
  (insertedWord subst_insertedWord inserted_digit recovered_at recovered_skip recovered_off compressed inverse_before_skip)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthResidueAlgebra (productVector subst_productVector productFold subst_productFold)
open HeckeColengthResidueFoldDeletion (monic_raw_product_fold_remove)
open HeckeColengthResidueDeterminant
  (factorData subst_factorData factorBody factor_body_at productTerm product_term_zero_at)
open TerminalJetResidueProducts (zeroCoordinates zero_coordinates_congr)

set_option autoImplicit false
set_option maxHeartbeats 510000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private theorem inserted_factor (A m p d : PTm k) (hp : Γ ⊢[PRAAx] lt p (succ m)) :
    Γ ⊢[PRAAx] inst2 factorBody p (factorData A (succ m) (insertedWord m p d)) ≐ cell A m p := by
  have hit := (inserted_digit m p d p hp hp).eqTrans (recovered_at m p d p (.eqRefl _))
  exact (factor_body_at A (succ m) (insertedWord m p d) p).eqTrans (cell_congr (.eqRefl _) hit (.eqRefl _))

private theorem retained_factor (A m p d i : PTm k)
    (hp : Γ ⊢[PRAAx] lt p (succ m)) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] inst2 factorBody (slot p i) (factorData A (succ m) (insertedWord m p d)) ≐
      inst2 factorBody i (factorData (minorTable A m p) m d) := by
  have slotRead := (inserted_digit m p d (slot p i) hp (slot_bound m p i hi)).eqTrans (recovered_skip m p d i)
  exact (factor_body_at A (succ m) (insertedWord m p d) (slot p i)).eqTrans
    ((cell_congr (.eqRefl A) slotRead (.eqRefl (slot p i))).eqTrans
      ((minor_lookup A m p (digit m d i) i (digit_bound m d i hi) hi).eqSymm.eqTrans
        (factor_body_at (minorTable A m p) m d i).eqSymm))

/-- Reinsert the last row label at the specified column. The literal
residue product splits through the same ordered smaller table. -/
theorem monic_residue_last_row_product (q D F S U A m p r : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hp : Γ ⊢[PRAAx] lt p (succ m)) (hr : Γ ⊢[PRAAx] lt r (count m)) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let q₀ := modulus P
    let T := productTable P C
    let D₀ := width P
    Γ ⊢[PRAAx] productTerm q₀ T D₀ U A (succ m) (unpackRank m (count m*p+r)) ≐
      productVector q₀ T D₀ (cell A m p) (productTerm q₀ T D₀ U (minorTable A m p) m r) := by
  intro C P q₀ T D₀
  let d := wordCode m r
  let x := factorData A (succ m) (insertedWord m p d)
  let y := factorData (minorTable A m p) m d
  have hWord : Γ ⊢[PRAAx] wordCode (succ m) (unpackRank m (count m*p+r)) ≐ insertedWord m p d :=
    grouped_word m p r hp hr
  have changeWord : Γ ⊢[PRAAx] productTerm q₀ T D₀ U A (succ m) (unpackRank m (count m*p+r)) ≐
      productFold factorBody q₀ T D₀ U (succ m) x := by
    unfold productTerm x
    ipra_congr (productFold factorBody (var 0) (var 1) (var 2) (var 3) (var 4)
      (factorData (var 5) (var 4) (var 6)) : PTm 7)
      with [.eqRefl q₀, .eqRefl T, .eqRefl D₀, .eqRefl U, .eqRefl (succ m), .eqRefl A, hWord]
  have values : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      inst2 factorBody (slot (Syn.shift p) (var 0)) (Syn.shift x) ≐ inst2 factorBody (var 0) (Syn.shift y)) := by
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
    let m' := Syn.shift m
    let p' := Syn.shift p
    have live : Δ ⊢[PRAAx] lt p' (succ m') := by
      simpa only [Δ, p', m', Syn.shift, ConciseIPRA.PTm.subst_succ] using (Order.shift_lt hp).wk
    simpa only [Δ, m', p', x, y, Syn.shift, subst_factorData, subst_minorTable, subst_insertedWord,
      ConciseIPRA.PTm.subst_succ] using retained_factor (Syn.shift A) m' p' (Syn.shift d) (var 0) live Prf.hyp0
  refine changeWord.eqTrans ((monic_raw_product_fold_remove factorBody factorBody q D F S U m p x y hq hD hF
    (Order.le_of_lt_succ hp) values).eqTrans ?_)
  unfold x
  change Γ ⊢[PRAAx] productVector q₀ T D₀ (inst2 factorBody p (factorData A (succ m) (insertedWord m p d)))
    (productFold factorBody q₀ T D₀ U m y) ≐ productVector q₀ T D₀ (cell A m p) (productFold factorBody q₀ T D₀ U m y)
  ipra_congr (productVector (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [.eqRefl q₀, .eqRefl T, .eqRefl D₀, inserted_factor A m p d hp, .eqRefl (productFold factorBody q₀ T D₀ U m y)]

/-- If the last-row factor is assigned to another column, the product
of the full retained word has a zero factor at the cleared column. -/
theorem residue_other_minor_block_zero (q T D U A m c p r : PTm k)
    (hc : Γ ⊢[PRAAx] lt c (succ m)) (hp : Γ ⊢[PRAAx] lt p (succ m)) (hr : Γ ⊢[PRAAx] lt r (count m))
    (hne : Γ ⊢[PRAAx] neg (c ≐ p))
    (columnZero : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      zeroCoordinates (cell (Syn.shift A) (var 0) (Syn.shift c)) (Syn.shift D))) :
    Γ ⊢[PRAAx] zeroCoordinates (productTerm q T D U A (succ m) (unpackRank m (count m*p+r))) D := by
  let d := wordCode m r
  let s := unpackRank m (count m*p+r)
  let b := digit m d (compressed p c)
  let i := digit (succ m) (wordCode (succ m) s) c
  have shiftWord : Γ ⊢[PRAAx] i ≐ digit (succ m) (insertedWord m p d) c := by
    have h : Γ ⊢[PRAAx] wordCode (succ m) s ≐ insertedWord m p d := grouped_word m p r hp hr
    unfold i
    ipra_congr (digit (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl (succ m), h, .eqRefl c]
  have row := shiftWord.eqTrans ((inserted_digit m p d c hp hc).eqTrans (recovered_off m p d c hne))
  have range : Γ ⊢[PRAAx] lt b m :=
    digit_bound m d (compressed p c) (inverse_before_skip m p c hp hc hne).andE₁
  have atRow : Γ ⊢[PRAAx] lt b m ⟶ zeroCoordinates (cell A b c) D := by
    ipra_simpa_inst [Fm.subst_imp, subst_lt, subst_cell, TerminalJetResidueProducts.subst_zeroCoordinates] using
      columnZero.allE b
  exact product_term_zero_at q T D U A (succ m) s c hc
    (zero_coordinates_congr D (cell_congr (.eqRefl A) row.eqSymm (.eqRefl c)) (atRow.impE range))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueMinorProducts
