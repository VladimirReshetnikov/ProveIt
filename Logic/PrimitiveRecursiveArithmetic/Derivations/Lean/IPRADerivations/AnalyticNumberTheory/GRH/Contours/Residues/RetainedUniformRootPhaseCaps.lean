import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedRootPhaseCaps
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedInteriorKernelCoordinates
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftContourPowerMesh

/-! # Root phase caps independent of the final kernel sampling clock -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedUniformRootPhaseCaps

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (reciprocal bounded_product_one bound_congr)
open GaussianRationalL1 (rawDen raw_den_positive)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianL1 (norm1)
open RetainedHorizontalContourGeometry (kernelDenominator)
open RetainedInteriorRootSquare (strictInterior realPositive realNegative imagPositive imagNegative)
open RetainedInteriorKernelCoordinates (rootAbscissa root_kernel_at)
open RetainedRectangleResidueSampling (rootKernel residueRow)
open RetainedLeftContourPowerMesh (kernel_numerator_bound)
open RetainedRightContourKernelError (phaseBudget)
open RetainedPoleStripGeometry (cap)
open RetainedSignedGaussianResidual (integerCap integer_cap_bounded)
open RetainedRootPhaseCaps (sharedCap computed_caps)
open RetainedInteriorWeightedPole (originalPole)
open RetainedInteriorCommonMesh (commonDenominator)
open RetainedRootPhaseSchedule (refinement clock scheduled_common_mesh_phase)
open RetainedRectangleRootSelection (crossingBit)
open CharacterMachinFullTurnName (fullTurnName)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

def kernelCap (y h J r : PTm n) : PTm n :=
  let D := kernelDenominator h (rootAbscissa J r) (rawDen r) (imagPositive r) (imagNegative r)
  (num 3*phaseBudget y h)*integerCap (reciprocal D)

/-- Only the numerator depends on the sampling clock. This cap also
covers outside occurrences with arbitrary signs or singular input for
the original total rational reciprocal program. -/
theorem kernel_cap (K y h J r : PTm n) (hy : Γ ⊢[PRAAx] le one y) :
    Γ ⊢[PRAAx] bounded (rootKernel K y h J r) (kernelCap y h J r) one := by
  let x := rootAbscissa J r
  let S := rawDen r
  let a := imagPositive r
  let b := imagNegative r
  let D := kernelDenominator h x S a b
  exact bound_congr (root_kernel_at K y h J r).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_product_one (kernel_numerator_bound K y h x S a b hy (raw_den_positive r))
      (integer_cap_bounded (reciprocal D)))

@[simp] private theorem subst_rootAbscissa {m : ℕ} (σ : Fin n → PTm m) (J r : PTm n) :
    Syn.subst σ (rootAbscissa J r) = rootAbscissa (Syn.subst σ J) (Syn.subst σ r) := by
  have pos (u : ZT n) : Syn.subst σ u.pos = (u.subst σ).pos := rfl
  have neg (u : ZT n) : Syn.subst σ u.neg = (u.subst σ).neg := rfl
  simp [rootAbscissa,realPositive,realNegative,pos,neg,ComplexLogarithmRemainder.subst_re]

@[simp] private theorem subst_imaginary {m : ℕ} (σ : Fin n → PTm m) (r : PTm n) :
    Syn.subst σ (imagPositive r) = imagPositive (Syn.subst σ r) ∧
      Syn.subst σ (imagNegative r) = imagNegative (Syn.subst σ r) := by
  have pos (u : ZT n) : Syn.subst σ u.pos = (u.subst σ).pos := rfl
  have neg (u : ZT n) : Syn.subst σ u.neg = (u.subst σ).neg := rfl
  simp [imagPositive,imagNegative,pos,neg,ComplexLogarithmRemainder.subst_im]

@[simp] private theorem subst_integerCap {m : ℕ} (σ : Fin n → PTm m) (z : PTm n) :
    Syn.subst σ (integerCap z) = integerCap (Syn.subst σ z) := by
  have pos (u : ZT n) : Syn.subst σ u.pos = (u.subst σ).pos := rfl
  have neg (u : ZT n) : Syn.subst σ u.neg = (u.subst σ).neg := rfl
  simp [integerCap,norm1,Foundations.GapDecision.zabs,pos,neg,
    ComplexLogarithmRemainder.subst_re,ComplexLogarithmRemainder.subst_im]

ipra_subst kernelCap [fun σ z => (subst_imaginary σ z).1,fun σ z => (subst_imaginary σ z).2]

private def data (y h J R : PTm n) : PTm n := pairT (pairT y h) (pairT J R)

private def body : PTm 2 :=
  kernelCap (fstT (fstT (var 1))) (sndT (fstT (var 1))) (fstT (sndT (var 1)))
    (entry (sndT (sndT (var 1))) (var 0))

private theorem body_at (y h J R i : PTm n) :
    Γ ⊢[PRAAx] inst2 body i (data y h J R) ≐ kernelCap y h J (entry R i) := by
  simp only [body,inst2,subst_kernelCap,subst_fstT,subst_sndT,subst_entry,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  have a := fst_pair (Γ := Γ) (pairT y h) (pairT J R)
  have b := snd_pair (Γ := Γ) (pairT y h) (pairT J R)
  ipra_congr (kernelCap (var 0) (var 1) (var 2) (entry (var 3) (var 4)) : PTm 5)
    with [a.fstE,a.sndE,b.fstE,b.sndE,.eqRefl i] using [data]

def capOfRoots (y h J S U R : PTm n) : PTm n :=
  sharedCap zero y h J S U R+ap2 (sumF body) (length R) (data y h J R)

@[simp] theorem subst_capOfRoots {m : ℕ} (σ : Fin n → PTm m) (y h J S U R : PTm n) :
    Syn.subst σ (capOfRoots y h J S U R) = capOfRoots (Syn.subst σ y) (Syn.subst σ h)
      (Syn.subst σ J) (Syn.subst σ S) (Syn.subst σ U) (Syn.subst σ R) := by
  have e : (fun i : Fin 7 => Syn.subst σ (![zero,y,h,J,S,U,R] i)) =
      ![zero,Syn.subst σ y,Syn.subst σ h,Syn.subst σ J,Syn.subst σ S,Syn.subst σ U,Syn.subst σ R] := by
    funext i
    fin_cases i <;> simp
  simp [capOfRoots,sharedCap,data,LeanProofs.IPRA.Foundations.BoundedSyntax.subst_pack,e]

theorem uniform_caps (K y h J S U R i : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (live : Γ ⊢[PRAAx] lt i (length R)) :
    let C := capOfRoots y h J S U R
    let r := entry R i
    Γ ⊢[PRAAx] le (cap J S U r) C ⋏ (le (S*rawDen r) C ⋏ bounded (rootKernel K y h J r) C one) := by
  let C := capOfRoots y h J S U R
  let r := entry R i
  let D := kernelCap y h J r
  let A := sharedCap zero y h J S U R
  let X := ap2 (sumF body) (length R) (data y h J R)
  have hA : Γ ⊢[PRAAx] le A C := le_add_right A X
  have old := computed_caps zero y h J S U R i live
  have hx : Γ ⊢[PRAAx] le D X :=
    le_congr (body_at y h J R i) (.eqRefl _) (term_le_sum body (x:=data y h J R) live)
  have hn : Γ ⊢[PRAAx] le D C := le_trans hx (le_add_left X A)
  exact .andI (le_trans old.andE₁ hA) (.andI (le_trans old.andE₂.andE₁ hA)
    (bounded_radius_mono _ _ _ _ _ (le_refl _) (le_refl _)
      (le_congr (Common.mul_one_right _).eqSymm (Common.mul_one_right _).eqSymm hn) (kernel_cap K y h J r hy)))

/-- The mesh and Machin phase clock now depend only on the original
geometry and returned roots. The kernel clock can be chosen afterwards. -/
theorem uniform_common_mesh_phase (K y h J S L U H R i z V reserve : PTm n)
    (hy : Γ ⊢[PRAAx] le one y)
    (hS : Γ ⊢[PRAAx] le one S) (hL : Γ ⊢[PRAAx] le L (two*S)) (hU : Γ ⊢[PRAAx] le U (S*H))
    (live : Γ ⊢[PRAAx] lt i (length R)) (hV : Γ ⊢[PRAAx] le one V)
    (strict : Γ ⊢[PRAAx] (crossingBit J S L U (entry R i) ≐ one) ⟶ strictInterior J S L U (entry R i)) :
    let C := capOfRoots y h J S U R
    let A := refinement C C H C V reserve*commonDenominator R
    Γ ⊢[PRAAx] distanceBounded (originalPole K y h J (A*S) (A*L) (A*U) H R i)
      (qmul (residueRow K y h J S L U (entry R i)) (ap2 fullTurnName (clock C V) z)) one V := by
  let C := capOfRoots y h J S U R
  have q := uniform_caps K y h J S U R i hy live
  exact scheduled_common_mesh_phase K y h J S L U H R i C C C one z V reserve
    hS hL hU live q.andE₁ q.andE₂.andE₁ (le_refl _) q.andE₂.andE₂ hV strict

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedUniformRootPhaseCaps
