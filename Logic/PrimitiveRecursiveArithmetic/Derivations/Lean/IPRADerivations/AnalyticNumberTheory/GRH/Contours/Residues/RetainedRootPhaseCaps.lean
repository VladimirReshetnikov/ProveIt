import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedRootPhaseSchedule
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedSignedGaussianResidual
import IPRADerivations.Core.SumLemmas

/-! # Compute the shared contour phase caps from the original root table -/

set_option autoImplicit false
set_option maxHeartbeats 350000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRootPhaseCaps

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedSyntax (pack projections projections_pack subst_pack)
open LeanProofs.IPRA.Foundations.BoundedFormulas (at1 at1_subst)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalL1 (rawDen rawGaussian subst_rawDen subst_rawGaussian)
open GaussianL1 (norm1)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open RetainedSignedGaussianResidual (integerCap integer_cap_bounded)
open RetainedPoleStripGeometry (cap)
open RetainedInteriorRootSquare (strictInterior realPositive realNegative imagPositive imagNegative)
open RetainedRectangleRootSelection (crossingBit)
open RetainedRectangleResidueSampling (rootKernel residueRow)
open RetainedInteriorWeightedPole (originalPole)
open RetainedInteriorCommonMesh (commonDenominator)
open RetainedRootPhaseSchedule (refinement clock scheduled_common_mesh_phase)
open CharacterMachinFullTurnName (fullTurnName)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def g (j : Fin 7) (d : PTm n) : PTm n := at1 (projections 7 j) d

@[simp] private theorem subst_g {m : ℕ} (j : Fin 7) (σ : Fin n → PTm m) (d : PTm n) :
    Syn.subst σ (g j d) = g j (Syn.subst σ d) := at1_subst _ _ _

@[simp] private theorem subst_cap {m : ℕ} (σ : Fin n → PTm m) (J S U r : PTm n) :
    Syn.subst σ (cap J S U r) = cap (Syn.subst σ J) (Syn.subst σ S) (Syn.subst σ U) (Syn.subst σ r) := by
  have pos (u : ZT n) : Syn.subst σ u.pos = (u.subst σ).pos := rfl
  have neg (u : ZT n) : Syn.subst σ u.neg = (u.subst σ).neg := rfl
  simp [cap,realPositive,realNegative,imagPositive,imagNegative,two,pos,neg,
    ComplexLogarithmRemainder.subst_re,ComplexLogarithmRemainder.subst_im]

@[simp] private theorem subst_integerCap {m : ℕ} (σ : Fin n → PTm m) (z : PTm n) :
    Syn.subst σ (integerCap z) = integerCap (Syn.subst σ z) := by
  have pos (u : ZT n) : Syn.subst σ u.pos = (u.subst σ).pos := rfl
  have neg (u : ZT n) : Syn.subst σ u.neg = (u.subst σ).neg := rfl
  simp [integerCap,norm1,Foundations.GapDecision.zabs,pos,neg,
    ComplexLogarithmRemainder.subst_re,ComplexLogarithmRemainder.subst_im]

def rowCost (p y h J S U r : PTm n) : PTm n :=
  (cap J S U r+S*rawDen r)+integerCap (rootKernel p y h J r)

ipra_subst rowCost

private def costBody : PTm 2 :=
  let d := var 1
  rowCost (g 0 d) (g 1 d) (g 2 d) (g 3 d) (g 4 d) (g 5 d) (entry (g 6 d) (var 0))

/-- One computable cap suffices for the translated box coordinates,
cleared distances and the actual residue kernel samples. -/
def sharedCap (p y h J S U R : PTm n) : PTm n :=
  ap2 (sumF costBody) (length R) (pack ![p,y,h,J,S,U,R])

private theorem row_at (p y h J S U R i : PTm n) :
    Γ ⊢[PRAAx] inst2 costBody i (pack ![p,y,h,J,S,U,R]) ≐ rowCost p y h J S U (entry R i) := by
  let args : Fin 7 → PTm n := ![p,y,h,J,S,U,R]
  let d := pack args
  have e (j : Fin 7) : Γ ⊢[PRAAx] g j d ≐ args j := projections_pack args j
  simp only [costBody,inst2,subst_rowCost,subst_g,subst_entry,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have a : Γ ⊢[PRAAx] rowCost (g 0 d) (g 1 d) (g 2 d) (g 3 d) (g 4 d) (g 5 d) (entry (g 6 d) i) ≐
      rowCost (args 0) (args 1) (args 2) (args 3) (args 4) (args 5) (entry (args 6) i) := by
    ipra_congr (rowCost (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (entry (var 6) (var 7)) : PTm 8)
      with [e 0,e 1,e 2,e 3,e 4,e 5,e 6,.eqRefl i]
  simpa [d,args] using a

theorem computed_caps (p y h J S U R i : PTm n) (live : Γ ⊢[PRAAx] lt i (length R)) :
    let C := sharedCap p y h J S U R
    let r := entry R i
    Γ ⊢[PRAAx] le (cap J S U r) C ⋏ (le (S*rawDen r) C ⋏ bounded (rootKernel p y h J r) C one) := by
  let C := sharedCap p y h J S U R
  let r := entry R i
  let B := integerCap (rootKernel p y h J r)
  have all : Γ ⊢[PRAAx] le (rowCost p y h J S U r) C :=
    le_congr (row_at p y h J S U R i) (.eqRefl _)
      (term_le_sum costBody (x:=pack ![p,y,h,J,S,U,R]) live)
  have a := le_trans (le_trans (le_add_right (cap J S U r) (S*rawDen r)) (le_add_right _ B)) all
  have b := le_trans (le_trans (le_add_left (S*rawDen r) (cap J S U r)) (le_add_right _ B)) all
  have c := le_trans (le_add_left B (cap J S U r+S*rawDen r)) all
  exact .andI a (.andI b (bounded_radius_mono _ B one C one (le_refl _) (le_refl _)
    (le_congr (Common.mul_one_right B).eqSymm (Common.mul_one_right C).eqSymm c)
    (integer_cap_bounded (rootKernel p y h J r))))

/-- The all-root schedule is determined by exact input codes and a
reserve for the other contour errors. The same mesh and phase clock
apply at every live occurrence. -/
theorem computed_common_mesh_phase (p y h J S L U Rheight R i z V reserve : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hL : Γ ⊢[PRAAx] le L (two*S))
    (hU : Γ ⊢[PRAAx] le U (S*Rheight))
    (live : Γ ⊢[PRAAx] lt i (length R))
    (hV : Γ ⊢[PRAAx] le one V)
    (strict : Γ ⊢[PRAAx] (crossingBit J S L U (entry R i) ≐ one) ⟶ strictInterior J S L U (entry R i)) :
    let C := sharedCap p y h J S U R
    let A := refinement C C Rheight C V reserve*commonDenominator R
    Γ ⊢[PRAAx] distanceBounded (originalPole p y h J (A*S) (A*L) (A*U) Rheight R i)
      (qmul (residueRow p y h J S L U (entry R i)) (ap2 fullTurnName (clock C V) z)) one V := by
  let C := sharedCap p y h J S U R
  have caps := computed_caps p y h J S U R i live
  exact scheduled_common_mesh_phase p y h J S L U Rheight R i C C C one z V reserve
    hS hL hU live caps.andE₁ caps.andE₂.andE₁ (le_refl _) caps.andE₂.andE₂ hV strict

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRootPhaseCaps
