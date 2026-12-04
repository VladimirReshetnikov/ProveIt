import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueAlgebra
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.TerminalRowMultiplicity
import IPRADerivations.Foundations.BoundedSyntax

/-!
# Zero absorption in the actual Hecke residue product fold

The induction uses the bounded test for all coordinates to vanish.
Every multiplication and residue coordinate uses the original tensor.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueZeroFold

open_ipra exports
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)
open TerminalJetResidueProducts (zeroCoordinates subst_zeroCoordinates zero_coordinates_at product_coordinate_zero)
open TerminalRowMultiplicity (digitRows digit_rows_at subst_digitRows)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula bit bit_subst bounded_reflection)
open HeckeColengthResidueAlgebra (productVector subst_productVector product_vector_at
  productFold subst_productFold product_fold_succ)

set_option autoImplicit false
set_option maxHeartbeats 720000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private theorem packed_zero_at (q D l : PTm k) (hl : Γ ⊢[PRAAx] lt l D) :
    Γ ⊢[PRAAx] entry (digitRows q D zero) l ≐ zero :=
  (digit_rows_at q zero hl).eqTrans
    ((congrAp2 remF (quo_zero (pw q l)) (.eqRefl q)).eqTrans (rem_zero q))

/-- The actual packed zero word vanishes in every live coordinate. -/
theorem packed_zero_coordinates (q D : PTm k) :
    Γ ⊢[PRAAx] zeroCoordinates (digitRows q D zero) D := by
  refine .allI (.impI ?_)
  simpa only [Syn.shift, subst_digitRows, ConciseIPRA.PTm.subst_zero] using
    packed_zero_at (Syn.shift q) (Syn.shift D) (var 0) Prf.hyp0

/-- The product vector is zero on the basis when either input vanishes
on the basis. -/
theorem product_vector_zero (q T D A B : PTm k)
    (h : Γ ⊢[PRAAx] zeroCoordinates A D ⋎ zeroCoordinates B D) :
    Γ ⊢[PRAAx] zeroCoordinates (productVector q T D A B) D := by
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift D) :: Γ.map Fm.shift
  have hs : Δ ⊢[PRAAx] zeroCoordinates (Syn.shift A) (Syn.shift D) ⋎
      zeroCoordinates (Syn.shift B) (Syn.shift D) := by
    simpa only [Δ, Fm.shift, Fm.subst_or, subst_zeroCoordinates, Syn.shift] using h.shift.wk
  have eq := (product_vector_at (Γ := Δ) (Syn.shift q) (Syn.shift T) (Syn.shift D)
    (Syn.shift A) (Syn.shift B) (var 0) Prf.hyp0).eqTrans
      (product_coordinate_zero _ _ _ _ _ _ hs)
  simpa only [Δ, Syn.shift, subst_productVector] using eq

private def zeroSyntax (D A : PTm k) : BFm k :=
  .all D (.eq (entry (Syn.shift A) (var 0)) zero)

private def zeroBit (D A : PTm k) : PTm k :=
  bit (zeroSyntax (var 0) (var 1)) ![D,A]

ipra_subst zeroBit [bit_subst]

private theorem zero_bit_reflect (D A : PTm k) :
    Γ ⊢[PRAAx] Fm.iff (zeroBit D A ≐ one) (zeroCoordinates A D) := by
  simpa only [zeroBit, zeroSyntax, zeroCoordinates, formula, Fm.subst_all, Fm.subst_imp, Fm.subst_eq,
    subst_lt, subst_entry, Syn.subst_var, Syn.up_zero, Syn.up_succ, Foundations.BoundedFormulas.subst_up_shift',
    ConciseIPRA.PTm.subst_zero, Matrix.cons_val_zero, Matrix.cons_val_one] using
    bounded_reflection (Γ := Γ) (zeroSyntax (var 0) (var 1)) ![D,A]

private theorem fold_index_congr (body : PTm 2) (q T D U x : PTm k) {a b : PTm k}
    (h : Γ ⊢[PRAAx] a ≐ b) : Γ ⊢[PRAAx] productFold body q T D U a x ≐ productFold body q T D U b x := by
  ipra_congr (productFold body (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [.eqRefl q, .eqRefl T, .eqRefl D, .eqRefl U, h, .eqRefl x]

private theorem zero_bit_congr (D : PTm k) {A B : PTm k}
    (h : Γ ⊢[PRAAx] A ≐ B) : Γ ⊢[PRAAx] zeroBit D A ≐ zeroBit D B := by
  ipra_congr (zeroBit (var 0) (var 1) : PTm 2) with [.eqRefl D, h]

private theorem zero_prefix_add (body : PTm 2) (q T D U j W x : PTm k)
    (h : Γ ⊢[PRAAx] zeroBit D (productFold body q T D U j x) ≐ one) :
    Γ ⊢[PRAAx] zeroBit D (productFold body q T D U (j + W) x) ≐ one := by
  have all : Γ ⊢[PRAAx] .all (zeroBit (Syn.shift D)
      (productFold body (Syn.shift q) (Syn.shift T) (Syn.shift D) (Syn.shift U)
        (Syn.shift j + var 0) (Syn.shift x)) ≐ one) := by
    ipra_qfind [subst_zeroBit, subst_productFold, PTm.subst_add]
    · exact (zero_bit_congr D (fold_index_congr body q T D U x (add_zero j))).eqTrans h
    · let q' := Syn.shift q
      let T' := Syn.shift T
      let D' := Syn.shift D
      let U' := Syn.shift U
      let j' := Syn.shift j
      let x' := Syn.shift x
      let Δ := (zeroBit D' (productFold body q' T' D' U' (j' + var 0) x') ≐ one) :: Γ.map Fm.shift
      have hPrev : Δ ⊢[PRAAx] zeroCoordinates (productFold body q' T' D' U' (j' + var 0) x') D' :=
        (zero_bit_reflect D' _).iffMp Prf.hyp0
      have step := (fold_index_congr (Γ := Δ) body q' T' D' U' x' (add_succ j' (var 0))).eqTrans
        (product_fold_succ body q' T' D' U' (j' + var 0) x')
      exact (zero_bit_congr D' step).eqTrans ((zero_bit_reflect _ _).iffMpr
        (product_vector_zero _ _ _ _ _ (.orI₁ hPrev)))
  simpa only [Fm.subst_eq, subst_zeroBit, subst_productFold, PTm.subst_add, Syn.subst_var,
    Syn.inst_zero, Syn.subst_inst_shift, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using all.allE W

/-- An actual zero factor forces every coordinate of the original
folded product to be zero. -/
theorem product_fold_zero_at (body : PTm 2) (q T D U N j x : PTm k)
    (hj : Γ ⊢[PRAAx] lt j N) (h : Γ ⊢[PRAAx] zeroCoordinates (inst2 body j x) D) :
    Γ ⊢[PRAAx] zeroCoordinates (productFold body q T D U N x) D := by
  have step := product_fold_succ (Γ := Γ) body q T D U j x
  have zeroStep := (zero_bit_congr D step).eqTrans ((zero_bit_reflect _ _).iffMpr
    (product_vector_zero _ _ _ _ _ (.orI₂ h)))
  exact (zero_bit_reflect D _).iffMp ((zero_bit_congr D
    (fold_index_congr body q T D U x (eq_add_of_le hj))).eqTrans
      (zero_prefix_add body q T D U (succ j) (monus N (succ j)) x zeroStep))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueZeroFold
