import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColengthResidueAlgebra
import IPRADerivations.Foundations.SequenceComposition

/-!
# Addition and distributivity of the coded Hecke residue vectors

Every sum is reduced coordinate by coordinate using the same modulus
as the multiplication tensor. The object equalities identify complete
vector codes.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueAdd

open_ipra exports
open LeanProofs.IPRA.Foundations.MasterCertificate
  (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_congr_bounded)
open HeckeColengthResidueAlgebra (productVector subst_productVector product_vector_at)
open TerminalJetResidueProducts (addedCoordinates product_coordinate_add_left product_coordinate_add_right)

set_option autoImplicit false
set_option maxHeartbeats 480000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def addCodeBody : PTm 2 :=
  rem (entry (fstT (sndT (var 1))) (var 0) + entry (sndT (sndT (var 1))) (var 0)) (fstT (var 1))

/-- Add the two vectors in their original common residue basis. -/
def sumVector (q D A B : PTm k) : PTm k := sequence addCodeBody D (pairT q (pairT A B))

ipra_subst sumVector [subst_sequence, subst_pairT]

theorem sum_vector_at (q D A B l : PTm k) (hl : Γ ⊢[PRAAx] lt l D) :
    Γ ⊢[PRAAx] entry (sumVector q D A B) l ≐ rem (entry A l + entry B l) q := by
  refine (sequence_decode addCodeBody hl).eqTrans ?_
  simp only [addCodeBody, inst2, rem, subst_ap2, PTm.subst_add, subst_entry, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have ab := snd_pair (Γ := Γ) q (pairT A B)
  exact congrAp2 remF
    (congrAdd (Foundations.SequenceComposition.entry_congr ab.fstE (.eqRefl l))
      (Foundations.SequenceComposition.entry_congr ab.sndE (.eqRefl l))) (fst_pair q _)

private theorem sum_vector_coordinates (q D A B : PTm k) :
    Γ ⊢[PRAAx] addedCoordinates q D A B (sumVector q D A B) := by
  refine .allI (.impI ?_)
  simpa only [Syn.shift, subst_sumVector] using
    sum_vector_at (Syn.shift q) (Syn.shift D) (Syn.shift A) (Syn.shift B) (var 0) Prf.hyp0

private theorem sequence_eq_of_live_entries (D A B : PTm k)
    (hA : ∃ (f : PTm 2) (x : PTm k), A = sequence f D x)
    (hB : ∃ (g : PTm 2) (y : PTm k), B = sequence g D y)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift D) ⟶
      entry (Syn.shift A) (var 0) ≐ entry (Syn.shift B) (var 0))) :
    Γ ⊢[PRAAx] A ≐ B := by
  obtain ⟨f, x, rfl⟩ := hA
  obtain ⟨g, y, rfl⟩ := hB
  refine sequence_congr_bounded f g D x y (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift D) :: Γ.map Fm.shift
  have live : Δ ⊢[PRAAx] lt (var 0) (Syn.shift D) := Prf.hyp0
  have atEntry : Δ ⊢[PRAAx] entry (sequence f (Syn.shift D) (Syn.shift x)) (var 0) ≐
      entry (sequence g (Syn.shift D) (Syn.shift y)) (var 0) := by
    simpa only [Δ, Syn.shift, subst_sequence] using h.allOpen.wk.impE live
  exact (sequence_decode f (x := Syn.shift x) live).eqSymm.eqTrans
    (atEntry.eqTrans (sequence_decode g (x := Syn.shift y) live))

/-- Left distributivity for complete codes under the same tensor
program used by the determinant. -/
theorem product_vector_add_left (q T D A B C : PTm k) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] productVector q T D (sumVector q D A B) C ≐
      sumVector q D (productVector q T D A C) (productVector q T D B C) := by
  refine sequence_eq_of_live_entries D _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift D) :: Γ.map Fm.shift
  let q' := Syn.shift q
  let T' := Syn.shift T
  let D' := Syn.shift D
  let A' := Syn.shift A
  let B' := Syn.shift B
  let C' := Syn.shift C
  let l : PTm (k+1) := var 0
  let S := sumVector q' D' A' B'
  have live : Δ ⊢[PRAAx] lt l D' := Prf.hyp0
  have hq' : Δ ⊢[PRAAx] le one q' := by simpa [Δ, q', Fm.shift, Syn.shift] using hq.shift.wk
  have left := (product_vector_at q' T' D' S C' l live).eqTrans
    (product_coordinate_add_left q' T' D' A' B' S C' l hq' (sum_vector_coordinates q' D' A' B'))
  have right := (sum_vector_at q' D' (productVector q' T' D' A' C') (productVector q' T' D' B' C') l live).eqTrans
    (congrAp2 remF (congrAdd (product_vector_at q' T' D' A' C' l live)
      (product_vector_at q' T' D' B' C' l live)) (.eqRefl q'))
  simpa only [Δ, q', T', D', A', B', C', l, S, Syn.shift, subst_productVector, subst_sumVector] using
    left.eqTrans right.eqSymm

/-- Right distributivity for the same complete product and sum
codes. -/
theorem product_vector_add_right (q T D C A B : PTm k) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] productVector q T D C (sumVector q D A B) ≐
      sumVector q D (productVector q T D C A) (productVector q T D C B) := by
  refine sequence_eq_of_live_entries D _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift D) :: Γ.map Fm.shift
  let q' := Syn.shift q
  let T' := Syn.shift T
  let D' := Syn.shift D
  let A' := Syn.shift A
  let B' := Syn.shift B
  let C' := Syn.shift C
  let l : PTm (k+1) := var 0
  let S := sumVector q' D' A' B'
  have live : Δ ⊢[PRAAx] lt l D' := Prf.hyp0
  have hq' : Δ ⊢[PRAAx] le one q' := by simpa [Δ, q', Fm.shift, Syn.shift] using hq.shift.wk
  have left := (product_vector_at q' T' D' C' S l live).eqTrans
    (product_coordinate_add_right q' T' D' C' A' B' S l hq' (sum_vector_coordinates q' D' A' B'))
  have right := (sum_vector_at q' D' (productVector q' T' D' C' A') (productVector q' T' D' C' B') l live).eqTrans
    (congrAp2 remF (congrAdd (product_vector_at q' T' D' C' A' l live)
      (product_vector_at q' T' D' C' B' l live)) (.eqRefl q'))
  simpa only [Δ, q', T', D', A', B', C', l, S, Syn.shift, subst_productVector, subst_sumVector] using
    left.eqTrans right.eqSymm

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueAdd
