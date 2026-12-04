import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthPackedMinor
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Comparison.TerminalJetResidueProducts
import IPRADerivations.Foundations.RuntimeAdjacentPermutationSwap

/-!
# The packed product tensor for the Hecke residue basis

The native multiplication word reads the output coordinate fastest.
This module decodes the word into the actual nested table needed by
the modular product program.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthPackedProducts

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (row rowBody row_body_at table table_body_at table_lookup subst_table)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA
  (termValue naturalTerms naturalTerms_sound)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode subst_sequence)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.RuntimeAdjacentPermutationSwap (digit_congr)
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_congr_bounded)
open HeckeColengthPackedMinor (modulus width read_digit)
open StandardArithmetic (eval_add eval_mul holds_lt)
open StandardGaussianFiniteFolds (eval_numeral)
open TerminalFiniteAlgebraEmbedding (basisProductEntry)
open TerminalJetResidueProducts (productCoordinate read_product_coordinate)

open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 180000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The native structure constant at `(i,j,l)` has address
`l + d*(j + d*i)` in the residue word. -/
def packedProductDigit (P C i j l : PTm k) : PTm k :=
  digit (modulus P) C (l + width P * (j + width P * i))

ipra_subst packedProductDigit [subst_digit, subst_fstT, subst_sndT]

private def vectorData (P C i j : PTm k) : PTm k := pairT (pairT P C) (pairT i j)

ipra_subst vectorData [subst_pairT]

private def vectorBody : PTm 2 :=
  packedProductDigit (fstT (fstT (var 1))) (sndT (fstT (var 1)))
    (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

private def vector (P C i j : PTm k) : PTm k :=
  sequence vectorBody (width P) (vectorData P C i j)

ipra_subst vector [subst_sequence, subst_vectorData, subst_fstT, subst_sndT]

private theorem vector_body_at (P C i j l : PTm k) :
    Γ ⊢[PRAAx] inst2 vectorBody l (vectorData P C i j) ≐ packedProductDigit P C i j l := by
  simp only [vectorBody, vectorData, inst2, subst_packedProductDigit, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have pc := fst_pair (Γ := Γ) (pairT P C) (pairT i j)
  have ij := snd_pair (Γ := Γ) (pairT P C) (pairT i j)
  ipra_congr (packedProductDigit (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [(congrFst pc).eqTrans (fst_pair P C), (congrSnd pc).eqTrans (snd_pair P C),
      (congrFst ij).eqTrans (fst_pair i j), (congrSnd ij).eqTrans (snd_pair i j), .eqRefl l]

private theorem vector_at (P C i j l : PTm k) (hl : Γ ⊢[PRAAx] lt l (width P)) :
    Γ ⊢[PRAAx] entry (vector P C i j) l ≐ packedProductDigit P C i j l :=
  (sequence_decode vectorBody hl).eqTrans (vector_body_at P C i j l)

private def tableBody : PTm 3 := vector (fstT (var 2)) (sndT (var 2)) (var 0) (var 1)

/-- Decode the native multiplication word into the table used by the
modular product program. -/
def productTable (P C : PTm k) : PTm k :=
  table tableBody (width P) (width P) (pairT P C)

ipra_subst productTable [subst_table, subst_pairT, subst_fstT, subst_sndT]

private theorem vector_dimensions (P Q C i j : PTm k)
    (hq : Γ ⊢[PRAAx] modulus P ≐ modulus Q) (hd : Γ ⊢[PRAAx] width P ≐ width Q) :
    Γ ⊢[PRAAx] vector P C i j ≐ vector Q C i j := by
  unfold vector
  refine (sequence_congr_bounded vectorBody vectorBody (width P)
    (vectorData P C i j) (vectorData Q C i j) ?_).eqTrans ?_
  · refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift (width P)) :: Γ.map Fm.shift
    let P' := Syn.shift P
    let Q' := Syn.shift Q
    let C' := Syn.shift C
    let i' := Syn.shift i
    let j' := Syn.shift j
    let l : PTm (k+1) := var 0
    have hq' : Δ ⊢[PRAAx] modulus P' ≐ modulus Q' := by
      simpa only [Δ, P', Q', Fm.shift, Fm.subst_eq, Syn.shift, subst_fstT] using hq.shift.wk
    have hd' : Δ ⊢[PRAAx] width P' ≐ width Q' := by
      simpa only [Δ, P', Q', Fm.shift, Fm.subst_eq, Syn.shift, subst_fstT, subst_sndT] using hd.shift.wk
    have atDigit : Δ ⊢[PRAAx] packedProductDigit P' C' i' j' l ≐ packedProductDigit Q' C' i' j' l := by
      unfold packedProductDigit
      exact digit_congr hq' (.eqRefl C')
        (congrAdd (.eqRefl l) (congrMul hd' (congrAdd (.eqRefl j') (congrMul hd' (.eqRefl i')))))
    have eq := (vector_body_at (Γ := Δ) P' C' i' j' l).eqTrans
      (atDigit.eqTrans (vector_body_at Q' C' i' j' l).eqSymm)
    simpa only [Δ, P', Q', C', i', j', l, Syn.shift, subst_vectorData] using eq
  · ipra_congr (sequence vectorBody (var 0) (var 1) : PTm 2)
      with [hd, .eqRefl (vectorData Q C i j)]

private theorem table_cell_body_at (P C i j : PTm k) :
    Γ ⊢[PRAAx] Syn.subst ![i,j,pairT P C] tableBody ≐ vector P C i j := by
  simp only [tableBody, subst_vector, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  ipra_congr (vector (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [fst_pair P C, snd_pair P C, .eqRefl i, .eqRefl j]

private theorem row_dimensions (P Q C D i : PTm k)
    (hq : Γ ⊢[PRAAx] modulus P ≐ modulus Q) (hd : Γ ⊢[PRAAx] width P ≐ width Q) :
    Γ ⊢[PRAAx] row tableBody D (pairT P C) i ≐ row tableBody D (pairT Q C) i := by
  refine sequence_congr_bounded (rowBody tableBody) (rowBody tableBody) D
    (pairT i (pairT P C)) (pairT i (pairT Q C)) (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift D) :: Γ.map Fm.shift
  let P' := Syn.shift P
  let Q' := Syn.shift Q
  let C' := Syn.shift C
  let i' := Syn.shift i
  let j : PTm (k+1) := var 0
  have hq' : Δ ⊢[PRAAx] modulus P' ≐ modulus Q' := by
    simpa only [Δ, P', Q', Fm.shift, Fm.subst_eq, Syn.shift, subst_fstT] using hq.shift.wk
  have hd' : Δ ⊢[PRAAx] width P' ≐ width Q' := by
    simpa only [Δ, P', Q', Fm.shift, Fm.subst_eq, Syn.shift, subst_fstT, subst_sndT] using hd.shift.wk
  have p := (row_body_at (Γ := Δ) tableBody (pairT P' C') i' j).eqTrans (table_cell_body_at P' C' i' j)
  have q := (row_body_at (Γ := Δ) tableBody (pairT Q' C') i' j).eqTrans (table_cell_body_at Q' C' i' j)
  simpa only [Δ, P', Q', C', i', j, Syn.shift, subst_pairT] using
    p.eqTrans ((vector_dimensions P' Q' C' i' j hq' hd').eqTrans q.eqSymm)

/-- The tensor decoded from a packed word depends on the packet
only through its residue modulus and basis width. -/
theorem product_table_dimensions (P Q C : PTm k)
    (hq : Γ ⊢[PRAAx] modulus P ≐ modulus Q) (hd : Γ ⊢[PRAAx] width P ≐ width Q) :
    Γ ⊢[PRAAx] productTable P C ≐ productTable Q C := by
  have same : Γ ⊢[PRAAx] table tableBody (width P) (width P) (pairT P C) ≐
      table tableBody (width P) (width P) (pairT Q C) := by
    refine sequence_congr_bounded (LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde.tableBody tableBody)
      (LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde.tableBody tableBody) (width P)
      (pairT (width P) (pairT P C)) (pairT (width P) (pairT Q C)) (.allI (.impI ?_))
    let Δ := lt (var 0) (Syn.shift (width P)) :: Γ.map Fm.shift
    let P' := Syn.shift P
    let Q' := Syn.shift Q
    let C' := Syn.shift C
    let i : PTm (k+1) := var 0
    have hq' : Δ ⊢[PRAAx] modulus P' ≐ modulus Q' := by
      simpa only [Δ, P', Q', Fm.shift, Fm.subst_eq, Syn.shift, subst_fstT] using hq.shift.wk
    have hd' : Δ ⊢[PRAAx] width P' ≐ width Q' := by
      simpa only [Δ, P', Q', Fm.shift, Fm.subst_eq, Syn.shift, subst_fstT, subst_sndT] using hd.shift.wk
    have p := (table_body_at (Γ := Δ) tableBody (width P') (pairT P' C') i)
    have q := (table_body_at (Γ := Δ) tableBody (width P') (pairT Q' C') i)
    simpa only [Δ, P', Q', C', i, Syn.shift, subst_pairT, subst_fstT, subst_sndT] using
      p.eqTrans ((row_dimensions P' Q' C' (width P') i hq' hd').eqTrans q.eqSymm)
  unfold productTable
  refine same.eqTrans ?_
  ipra_congr (table tableBody (var 0) (var 1) (var 2) : PTm 3)
    with [hd, hd, .eqRefl (pairT Q C)]

theorem product_table_coordinate_at (P C i j l : PTm k)
    (hi : Γ ⊢[PRAAx] lt i (width P)) (hj : Γ ⊢[PRAAx] lt j (width P))
    (hl : Γ ⊢[PRAAx] lt l (width P)) :
    Γ ⊢[PRAAx] basisProductEntry (productTable P C) i j l ≐ packedProductDigit P C i j l := by
  have h := table_lookup tableBody (width P) (width P) (pairT P C) i j hi hj
  have hCell := h.eqTrans (table_cell_body_at P C i j)
  exact (LeanProofs.IPRA.Foundations.SequenceComposition.entry_congr hCell (.eqRefl l)).eqTrans
    (vector_at P C i j l hl)

/-- The actual modular product program supplied with the native word
computes the contraction of the packed structure constants. -/
theorem read_packed_product_coordinate (P C A B l : PTm k) (e : Fin k → ℕ)
    (hq : 0 < termValue (modulus P) e) (hl : termValue l e < termValue (width P) e) :
    let q := termValue (modulus P) e
    let d := termValue (width P) e
    (termValue (productCoordinate (modulus P) (productTable P C) (width P) A B l) e : ZMod q) =
      ∑ i : Fin d, ∑ j : Fin d,
        (termValue (entry A (num i.val)) e : ZMod q) * (termValue (entry B (num j.val)) e : ZMod q) *
          (((termValue C e / q^(termValue l e + d*(j.val + d*i.val))) % q : ℕ) : ZMod q) := by
  dsimp only
  rw [read_product_coordinate _ _ _ _ _ _ e hq]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  let Δ := [lt l (width P), lt (num j.val) (width P), lt (num i.val) (width P)]
  have proof := product_table_coordinate_at (Γ := Δ) P C (num i.val) (num j.val) l
    Prf.hyp0.wk.wk Prf.hyp0.wk Prf.hyp0
  have hi := (holds_lt (num i.val) (width P) e).2 (by simpa only [eval_numeral] using i.isLt)
  have hj := (holds_lt (num j.val) (width P) e).2 (by simpa only [eval_numeral] using j.isLt)
  have hl' := (holds_lt l (width P) e).2 hl
  have h := naturalTerms_sound proof e (by simp [Δ, hi, hj, hl'])
  change termValue (basisProductEntry (productTable P C) (num i.val) (num j.val) l) e =
    termValue (packedProductDigit P C (num i.val) (num j.val) l) e at h
  rw [h, packedProductDigit, read_digit _ _ _ e hq]
  simp only [eval_add, eval_mul, eval_numeral]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthPackedProducts
