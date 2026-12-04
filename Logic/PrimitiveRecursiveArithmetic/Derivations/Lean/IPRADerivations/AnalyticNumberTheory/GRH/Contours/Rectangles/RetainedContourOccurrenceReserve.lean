import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedInteriorRegularTolerance
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedExteriorWeightedCommonMesh
import IPRADerivations.Core.SumLemmas

/-! # One primitive-recursive reserve for every returned occurrence -/

set_option autoImplicit false
set_option maxHeartbeats 560000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedContourOccurrenceReserve

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedSyntax (pack projections projections_pack subst_pack)
open LeanProofs.IPRA.Foundations.BoundedFormulas (at1 at1_subst)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalL1 (rawDen)
open RetainedPoleMeshTranslation (Rotation)
open RetainedInteriorRegularTolerance (regularMeshFloor regularDegree)
open RetainedExteriorWeightedMesh (meshReserve)
open RetainedExteriorWeightedBuffer (weightedDegree)
open RetainedWeightedColumnTolerance (mesh)
open RetainedPolynomialContourFold (meshFloor)
open RetainedKernelNumeratorPolynomial (requiredClock)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst regularDegree
ipra_subst weightedDegree
ipra_subst meshFloor [two]
ipra_subst regularMeshFloor [two]
ipra_subst mesh [two]
ipra_subst meshReserve

/-- Each selected root pays both possible polynomial contour estimates
and its independent original kernel sample clock. -/
def entryReserve (p B H C Q J r y h V : PTm n) : PTm n :=
  (regularMeshFloor p B H y h J r V+meshReserve p B H C Q J r y h V)+
    requiredClock p B (H+two) (rawDen r)

ipra_subst entryReserve [two]

private def data (p B H C Q J y h V R : PTm n) : PTm n := pack ![p,B,H,C,Q,J,y,h,V,R]

private def field (j : Fin 10) (u : PTm n) : PTm n := at1 (projections 10 j) u

@[simp] private theorem subst_field {m : ℕ} (σ : Fin n → PTm m) (j : Fin 10) (u : PTm n) :
    Syn.subst σ (field j u) = field j (Syn.subst σ u) := at1_subst _ _ _

private def body : PTm 2 :=
  let a := var 1
  entryReserve (field 0 a) (field 1 a) (field 2 a) (field 3 a) (field 4 a) (field 5 a)
    (entry (field 9 a) (var 0)) (field 6 a) (field 7 a) (field 8 a)

ipra_subst data [subst_pack]

private theorem body_at (p B H C Q J y h V R i : PTm n) :
    Γ ⊢[PRAAx] inst2 body i (data p B H C Q J y h V R) ≐ entryReserve p B H C Q J (entry R i) y h V := by
  let args : Fin 10 → PTm n := ![p,B,H,C,Q,J,y,h,V,R]
  let u := pack args
  have read (k : Fin 10) : Γ ⊢[PRAAx] field k u ≐ args k := projections_pack args k
  simp only [body,inst2,subst_entryReserve,subst_field,subst_entry,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have eq : Γ ⊢[PRAAx] entryReserve (field 0 u) (field 1 u) (field 2 u) (field 3 u) (field 4 u) (field 5 u)
      (entry (field 9 u) i) (field 6 u) (field 7 u) (field 8 u) ≐
      entryReserve (args 0) (args 1) (args 2) (args 3) (args 4) (args 5) (entry (args 9) i)
        (args 6) (args 7) (args 8) := by
    ipra_congr (entryReserve (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)
      (entry (var 9) (var 10)) (var 6) (var 7) (var 8) : PTm 11)
      with [read 0,read 1,read 2,read 3,read 4,read 5,read 6,read 7,read 8,read 9,.eqRefl i]
  simpa [args,u,data] using eq

def reserve (p B H C Q J y h V R : PTm n) : PTm n :=
  ap2 (sumF body) (length R) (data p B H C Q J y h V R)

ipra_subst reserve

/-- Each live occurrence's two mesh floors and sample-clock floor are
paid by one sum over the original returned root list. -/
theorem entry_paid (p B H C Q J y h V R i : PTm n) (live : Γ ⊢[PRAAx] lt i (length R)) :
    let r := entry R i
    let A := reserve p B H C Q J y h V R
    Γ ⊢[PRAAx] le (regularMeshFloor p B H y h J r V) A ⋏
      (le (meshReserve p B H C Q J r y h V) A ⋏ le (requiredClock p B (H+two) (rawDen r)) A) := by
  let r := entry R i
  have full := le_congr (body_at p B H C Q J y h V R i) (.eqRefl _)
    (term_le_sum body (x := data p B H C Q J y h V R) live)
  exact .andI (le_trans (le_trans (le_add_right _ _) (le_add_right _ _)) full)
    (.andI (le_trans (le_trans (le_add_left _ _) (le_add_right _ _)) full) (le_trans (le_add_left _ _) full))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedContourOccurrenceReserve
