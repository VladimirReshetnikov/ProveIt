import IPRADerivations.Analysis.Polynomials.CompanionMatrices.GaussianMonicOrbitCoordinates
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.GaussianMonicHornerOrbit

/-!
# Original multiplication by a controlled monic remainder

The unreduced polynomial's cyclic orbit weights give the computed
matrix for multiplication by its controlled remainder. The matrix
readback preserves the existing ascending output row convention.
-/

namespace LeanProofs.IPRA.Analysis.GaussianMonicRemainderMatrix

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape values subst_values)
open GaussianPolynomialMonicHornerReduction
  (remainder subst_remainder width subst_width stage_shape)
open GaussianPolynomialMultiplicationMatrix
  (stage subst_stage stage_zero normalized_values_entry slot slot_range matrix)
open GaussianScalarDeterminant (evaluatedTable)
open GaussianMonicCompanionAction (multiplication_matrix_cell)
open GaussianMonicShiftedOrbit (weighted subst_weighted)
open GaussianMonicOrbitCoordinates (stageCoordinates literal_stage_from_coordinates)
open GaussianMonicHornerOrbit (actual_prefix_orbit prefixOrbit)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem initial_coordinates (F H m a c N x : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hF : Γ ⊢[PRAAx] rowShape F m c)
    (hH : Γ ⊢[PRAAx] rowShape H (succ N) a) : Γ ⊢[PRAAx]
    stageCoordinates F (remainder F H m a c N) m (width a c (succ N)) c x (succ N)
      (values H (succ N) x) zero := by
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
  let F' := Syn.shift F
  let H' := Syn.shift H
  let m' := Syn.shift m
  let a' := Syn.shift a
  let c' := Syn.shift c
  let N' := Syn.shift N
  let x' := Syn.shift x
  let R := remainder F' H' m' a' c' N'
  let d := width a' c' (succ N')
  have mm : Δ ⊢[PRAAx] le one m' := by simpa [Δ,m',Fm.shift,Syn.shift] using hm.shift.wk
  have ff : Δ ⊢[PRAAx] rowShape F' m' c' := by
    simpa only [Δ,F',m',c',Fm.shift,Syn.shift,subst_rowShape] using hF.shift.wk
  have hh : Δ ⊢[PRAAx] rowShape H' (succ N') a' := by
    simpa only [Δ,H',N',a',Fm.shift,Syn.shift,subst_rowShape,ConciseIPRA.PTm.subst_succ] using hH.shift.wk
  have first := GaussianPolynomialMonicCompanion.values_congr (stage_zero (Γ := Δ) F' R m' d c')
    (.eqRefl m') (.eqRefl x')
  have e := (entry_congr first (.eqRefl (var 0))).eqTrans
    ((normalized_values_entry (Γ := Δ) R m' (var 0) x' Prf.hyp0).eqTrans
      (actual_prefix_orbit F' H' m' a' c' (succ N') x' (succ N') (var 0) mm ff hh
        (le_refl (succ N')) Prf.hyp0))
  simpa only [Δ,F',H',m',a',c',N',x',R,d,Syn.shift,subst_entry,subst_cell,subst_values,
    subst_stage,subst_remainder,subst_width,subst_weighted,prefixOrbit,
    ConciseIPRA.PTm.subst_zero,ConciseIPRA.PTm.subst_succ] using e

theorem remainder_stage_orbit (F H m a c N x j r : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hF : Γ ⊢[PRAAx] rowShape F m c)
    (hH : Γ ⊢[PRAAx] rowShape H (succ N) a) (hr : Γ ⊢[PRAAx] lt r m) : Γ ⊢[PRAAx]
    entry (values (stage F (remainder F H m a c N) m (width a c (succ N)) c j) m x) r ≐
      cell (weighted F m c x (succ N) j (values H (succ N) x)) r zero :=
  literal_stage_from_coordinates F (remainder F H m a c N) m (width a c (succ N)) c x (succ N)
    (values H (succ N) x) j r hm hF (stage_shape F H m a c (succ N)) (initial_coordinates F H m a c N x hm hF hH) hr

/-- Each cell of the existing multiplication matrix of the computed
remainder evaluates to the unreduced input's weighted orbit at the
original column exponent. -/
theorem remainder_matrix_orbit (F H m a c N x r j : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hF : Γ ⊢[PRAAx] rowShape F m c)
    (hH : Γ ⊢[PRAAx] rowShape H (succ N) a)
    (hr : Γ ⊢[PRAAx] lt r m) (hj : Γ ⊢[PRAAx] lt j m) : Γ ⊢[PRAAx]
    cell (evaluatedTable (matrix F (remainder F H m a c N) m (width a c (succ N)) c) m x) r j ≐
      cell (weighted F m c x (succ N) j (values H (succ N) x)) (slot m r) zero :=
  (multiplication_matrix_cell F (remainder F H m a c N) m (width a c (succ N)) c x r j hr hj).eqTrans
    (remainder_stage_orbit F H m a c N x j (slot m r) hm hF hH (slot_range _ _ hr))

theorem actual_remainder_matrix_orbit_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 9
    (le one (var 2) ⟶ rowShape (var 0) (var 2) (var 4) ⟶ rowShape (var 1) (succ (var 5)) (var 3) ⟶
      lt (var 7) (var 2) ⟶ lt (var 8) (var 2) ⟶
      cell (evaluatedTable (matrix (var 0) (remainder (var 0) (var 1) (var 2) (var 3) (var 4) (var 5))
        (var 2) (width (var 3) (var 4) (succ (var 5))) (var 4)) (var 2) (var 6)) (var 7) (var 8) ≐
      cell (weighted (var 0) (var 2) (var 4) (var 6) (succ (var 5)) (var 8)
        (values (var 1) (succ (var 5)) (var 6))) (slot (var 2) (var 7)) zero) :=
  closeUniv 9 (.impI (.impI (.impI (.impI (.impI
    (remainder_matrix_orbit _ _ _ _ _ _ _ _ _ Prf.hyp1.wk.wk.wk Prf.hyp1.wk.wk hyp2 Prf.hyp1 Prf.hyp0))))))

end LeanProofs.IPRA.Analysis.GaussianMonicRemainderMatrix
