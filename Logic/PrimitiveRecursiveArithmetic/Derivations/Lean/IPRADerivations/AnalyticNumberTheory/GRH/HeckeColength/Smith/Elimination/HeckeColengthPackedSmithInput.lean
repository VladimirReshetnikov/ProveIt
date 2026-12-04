import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthRectangularQuotientReading
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthRawWordEdge

/-! Decode the original projected family using its exact residue-word addresses. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthPackedSmithInput

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open RiemannIPRA (termValue naturalTerms_sound)
open StandardArithmetic (holds_lt)
open StandardGaussianFiniteFolds (eval_numeral)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (table table_lookup subst_table)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthRawResidueInput (rawInputVector subst_rawInputVector read_raw_input_vector)
open HeckeColengthRawWordEdge (readRawRow)
open HeckeColengthRectangularQuotientReading (readRectangularResidueMatrix)
open HeckeColengthResidueAlgebra (readResidueVector read_residue_vector_of_value_eq)

set_option autoImplicit false
set_option maxHeartbeats 430000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def projectedBody : PTm 3 :=
  rawInputVector (fstT (var 2)) (fstT (sndT (var 2))) (var 1 + sndT (sndT (var 2))*var 0)

/-- Row `i` and projected coordinate `j` are stored at address
`j + r*i`, with the local basis digit varying fastest. -/
def packedSmithInput (P W n r : PTm k) : PTm k :=
  table projectedBody n r (pairT P (pairT W r))

ipra_subst packedSmithInput [subst_table, subst_pairT]

theorem packed_smith_input_at (P W n r i j : PTm k)
    (hi : Γ ⊢[PRAAx] lt i n) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] cell (packedSmithInput P W n r) i j ≐ rawInputVector P W (j+r*i) := by
  refine (table_lookup projectedBody n r (pairT P (pairT W r)) i j hi hj).eqTrans ?_
  simp only [projectedBody, subst_rawInputVector, PTm.subst_add, PTm.subst_mul, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  let y := pairT P (pairT W r)
  have wr := snd_pair (Γ := Γ) P (pairT W r)
  change Γ ⊢[PRAAx] rawInputVector (fstT y) (fstT (sndT y)) (j + sndT (sndT y)*i) ≐
    rawInputVector P W (j+r*i)
  ipra_congr (rawInputVector (var 0) (var 1) (var 2 + var 3*var 4) : PTm 5)
    with [fst_pair P (pairT W r), (congrFst wr).eqTrans (fst_pair W r), .eqRefl j,
      (congrSnd wr).eqTrans (snd_pair W r), .eqRefl i]

/-- Read the actual compiler output along the original monic
coordinate word, with the original row and column addresses. -/
theorem read_packed_smith_input {R : Type*} [CommRing R] {e : Fin k → ℕ} {P : PTm k}
    (φ : ZMod (termValue (modulus P) e) →+* R) (W n r : PTm k) (hq : 0 < termValue (modulus P) e)
    (basis : Fin (termValue (width P) e) → R) :
    readRectangularResidueMatrix φ (packedSmithInput P W n r) n r (width P) basis =
      fun i j => readRawRow φ W (num j.val + r*num i.val) basis := by
  ext i j
  let i' : PTm k := num i.val
  let j' : PTm k := num j.val
  let Δ := [lt j' r, lt i' n]
  have hi := (holds_lt i' n e).2 (by simpa only [i', eval_numeral] using i.isLt)
  have hj := (holds_lt j' r e).2 (by simpa only [j', eval_numeral] using j.isLt)
  have addr := naturalTerms_sound (packed_smith_input_at (Γ := Δ) P W n r i' j' Prf.hyp0.wk Prf.hyp0)
    e (by simp [Δ, hi, hj])
  change readResidueVector φ (cell (packedSmithInput P W n r) i' j') (width P) basis =
    readRawRow φ W (j' + r*i') basis
  rw [read_residue_vector_of_value_eq φ (width P) basis addr]
  unfold readResidueVector readRawRow
  simp_rw [read_raw_input_vector _ _ _ e hq]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthPackedSmithInput
