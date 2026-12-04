import IPRADerivations.AnalyticNumberTheory.GRH.RetainedHorizontalCostBoxes
import IPRADerivations.AnalyticNumberTheory.GRH.RetainedContourGuardScaling
import IPRADerivations.Foundations.AffineBandCount

/-!
# Forbidden abscissae on the original left mesh

Count the marks in the inverse-threshold band of a fixed returned root.
At the report's safety denominator, this is exactly the failure test for
the root's real guard. The common rectangle mesh preserves the guard.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftForbiddenAbscissa

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.BoundedSyntax
  (BFm bit bit_subst formula_subst bounded_reflection)
open LeanProofs.IPRA.Foundations.AffineBandCount (span scaled_count_le)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank)
open RetainedHorizontalContourClearance (rootGapDenominator subst_rootGapDenominator)
open RetainedVerticalContourClearance (realGapNumerator realGuard subst_realGapNumerator subst_realGuard)
open RetainedSelectedMeshSchedule (reportLeftDivisions reportHeightDivisions safetyDenominator)
open RetainedRectangleRootSelection (meshDenominator leftNumerator)
open RetainedHorizontalCostBoxes (real_affine_gap_span)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def strictTest : BFm 2 := BFm.lt (var 0) (var 1)

def bandBit (J N r T b : PTm n) : PTm n :=
  let S := num 8*N
  bit strictTest ![T*realGapNumerator J (two*N+b) S r, one*rootGapDenominator S r]

@[simp] theorem subst_bandBit {m : ℕ} (σ : Fin n → PTm m) (J N r T b : PTm n) :
    Syn.subst σ (bandBit J N r T b) =
      bandBit (Syn.subst σ J) (Syn.subst σ N) (Syn.subst σ r) (Syn.subst σ T) (Syn.subst σ b) := by
  simp only [bandBit, bit_subst]
  congr 1
  funext i
  fin_cases i <;> change Syn.subst σ (_*_) = _*_ <;>
    simp only [PTm.subst_mul, PTm.subst_add, subst_realGapNumerator, subst_rootGapDenominator,
      PTm.subst_num, PTm.subst_succ, PTm.subst_zero, two, one]

theorem band_bit_cases (J N r T b : PTm n) :
    Γ ⊢[PRAAx] (bandBit J N r T b ≐ zero) ⋎ (bandBit J N r T b ≐ one) :=
  LeanProofs.IPRA.Foundations.BoundedSyntax.bit_cases strictTest _

theorem band_bit_one_iff (J N r T b : PTm n) :
    let S := num 8*N
    Γ ⊢[PRAAx] Fm.iff (bandBit J N r T b ≐ one)
      (lt (T*realGapNumerator J (two*N+b) S r) (one*rootGapDenominator S r)) := by
  intro S
  have h := bounded_reflection (Γ := Γ) strictTest
     ![T*realGapNumerator J (two*N+b) S r, one*rootGapDenominator S r]
  rw [← formula_subst] at h
  simpa only [bandBit, S, strictTest, BFm.lt, BFm.le, BFm.subst,
    LeanProofs.IPRA.Foundations.BoundedSyntax.formula,
    PTm.subst_monus, PTm.subst_succ, PTm.subst_zero, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, lt, le] using h

def bandData (J N r T : PTm n) : PTm n := pairT (pairT J N) (pairT r T)

ipra_subst bandData

def bandBody : PTm 2 :=
  let p := fstT (var 1)
  let q := sndT (var 1)
  bandBit (fstT p) (sndT p) (fstT q) (sndT q) (var 0)

theorem band_body_at (J N r T b : PTm n) :
    Γ ⊢[PRAAx] inst2 bandBody b (bandData J N r T) ≐ bandBit J N r T b := by
  simp only [bandBody, inst2, subst_bandBit, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have p := fst_pair (Γ := Γ) (pairT J N) (pairT r T)
  have q := snd_pair (Γ := Γ) (pairT J N) (pairT r T)
  ipra_congr (bandBit (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [p.fstE, p.sndE, q.fstE, q.sndE, .eqRefl b] using [bandData, subst_bandBit]

/-- Count the marks in the band, including both endpoints of the mesh. -/
def bandCount (J N r T : PTm n) : PTm n :=
  rank bandBody (succ N) (bandData J N r T)

theorem band_count_scaled (J N r T : PTm n) :
    Γ ⊢[PRAAx] le (T*bandCount J N r T) (two*(num 8*N)+T) := by
  refine scaled_count_le (.allI (.allI (.impI (.impI ?_))))
  let s (a : PTm n) := Syn.shift (Syn.shift a)
  let d := bandData (s J) (s N) (s r) (s T)
  let kept (i : PTm (n+2)) := lt i (succ (s N)) ⋏ neg (inst2 bandBody i d ≐ zero)
  let Δ := kept (var 0) :: kept (var 1) :: (Γ.map Fm.shift).map Fm.shift
  have close (i : PTm (n+2)) (h : Δ ⊢[PRAAx] kept i) :
      Δ ⊢[PRAAx] lt (s T*realGapNumerator (s J) (two*s N+i) (num 8*s N) (s r))
        (one*rootGapDenominator (num 8*s N) (s r)) := by
    have nz := Order.ne_zero_congr (band_body_at (s J) (s N) (s r) (s T) i) h.andE₂
    exact .orE (band_bit_cases (s J) (s N) (s r) (s T) i)
      (.botE _ (.impE nz.wk Prf.hyp0)) ((band_bit_one_iff (s J) (s N) (s r) (s T) i).wk.iffMp Prf.hyp0)
  have result := real_affine_gap_span (s J) (two*s N) (num 8*s N) (var 1) (var 0) (s r) (s T)
    (close (var 1) Prf.hyp1) (close (var 0) Prf.hyp0)
  simpa only [span, s, Δ, kept, d, Syn.shift, subst_bandData, PTm.subst_mul,
    PTm.subst_num, PTm.subst_succ, PTm.subst_zero, two, one] using result

/-- At the report's original safety threshold, bound the number of marks
forbidden by one returned root occurrence. -/
theorem report_forbidden_count_scaled (J R y h r : PTm n) :
    let N := reportLeftDivisions R J y h
    let G := safetyDenominator R
    Γ ⊢[PRAAx] le (G*bandCount J N r G) (num 16*N+G) := by
  intro N G
  exact le_congr (.eqRefl _) (by ipra_ring) (band_count_scaled J N r G)

/-- Every root passes the exact band test at this mark. -/
def clearAt (J R N b : PTm n) : Fm PTm n :=
  .all (lt (var 0) (length (Syn.shift R)) ⟶
    (bandBit (Syn.shift J) (Syn.shift N) (entry (Syn.shift R) (var 0))
      (safetyDenominator (Syn.shift R)) (Syn.shift b) ≐ zero))

theorem reduced_guard_of_clear (J R N b : PTm n) (h : Γ ⊢[PRAAx] clearAt J R N b) :
    Γ ⊢[PRAAx] realGuard R J (two*N+b) (num 8*N) one (safetyDenominator R) := by
  refine .allI (.impI ?_)
  let s (a : PTm n) := Syn.shift a
  let Δ := lt (var 0) (length (s R)) :: Γ.map Fm.shift
  let r := entry (s R) (var 0)
  let G := safetyDenominator (s R)
  let q := G*realGapNumerator (s J) (two*s N+s b) (num 8*s N) r
  let p := one*rootGapDenominator (num 8*s N) r
  have safe : Δ ⊢[PRAAx] bandBit (s J) (s N) r G (s b) ≐ zero :=
    h.allOpen.wk.impE Prf.hyp0
  have cmp : Δ ⊢[PRAAx] le p q := by
    refine .orE (lt_or_le q p) ?_ Prf.hyp0
    have hit := (band_bit_one_iff (Γ := Δ) (s J) (s N) r G (s b)).wk.iffMpr
      (Prf.hyp0 : lt q p :: Δ ⊢[PRAAx] lt q p)
    exact LeanProofs.IPRA.Foundations.BoundedReflection.one_ne_zero _ (hit.eqSymm.eqTrans safe.wk)
  simpa only [s, Δ, r, G, p, q, Syn.shift, PTm.subst_mul, PTm.subst_add,
    PTm.subst_num, PTm.subst_succ, PTm.subst_zero, one, two,
    RetainedHorizontalForbiddenHeight.subst_safetyDenominator] using cmp

/-- The reduced abscissa guard is the actual left edge guard on the
common rectangle mesh. -/
theorem common_guard_of_clear (J R N M b : PTm n) (h : Γ ⊢[PRAAx] clearAt J R N b) :
    Γ ⊢[PRAAx] realGuard R J (leftNumerator N M b) (meshDenominator N M) one (safetyDenominator R) := by
  let L := two*N+b
  let S := num 8*N
  let G := safetyDenominator R
  let P : Fm PTm 6 := realGuard (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)
  have scaled := RetainedContourGuardScaling.real_guard_scale M R J L S one G (reduced_guard_of_clear J R N b h)
  have swapL : Γ ⊢[PRAAx] M*L ≐ leftNumerator N M b := mul_comm M L
  have swapS : Γ ⊢[PRAAx] M*S ≐ meshDenominator N M := mul_comm M S
  exact (by
    simpa [P] using
      (Prf.eqSubst P ![R,J,M*L,M*S,one,G] ![R,J,leftNumerator N M b,meshDenominator N M,one,G]
        (fun i => by fin_cases i <;> first | exact swapL | exact swapS | exact .eqRefl _)
        (by simpa [P] using scaled)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftForbiddenAbscissa
