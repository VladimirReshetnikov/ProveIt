import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedCrossedRootBinRadius
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftBinDiskCount

/-! The literal residue crossing bit, exact signed floor, and tight bin
radius are certified on the same original occurrence table. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCrossedRootBinMask

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm bit formula bit_subst formula_subst bounded_reflection bit_cases)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open LeanProofs.IPRA.Probability.Variance (ad)
open GaussianRationalL1 (rawDen subst_rawDen)
open GaussianRationalSyntheticDivision (canonicalCoefficients canonical_coefficient_at subst_canonicalCoefficients)
open RetainedRectangleRootSelection (crossingBit subst_crossingBit)
open RetainedInteriorRootSquare (strictInterior imagPositive imagNegative)
open RetainedCrossedRootBin (absoluteOrdinate binIndex)
open RetainedCrossedRootBinRadius (assigned_normalized_bin_radius)
open RetainedHorizontalWideChart (binCenter)
open RetainedLeftBinDiskCount (binaryMask selectedRadiusAt)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst imagPositive [ComplexLogarithmRemainder.im]
ipra_subst imagNegative [ComplexLogarithmRemainder.im]
ipra_subst absoluteOrdinate [ad,subst_imagPositive,subst_imagNegative]
ipra_subst binIndex [subst_absoluteOrdinate,subst_rawDen]

private def signSyntax (r : PTm n) (top : Bool) : BFm n :=
  if top then .le (imagNegative r) (imagPositive r) else .lt (imagPositive r) (imagNegative r)

@[simp] private theorem subst_signSyntax {m : ℕ} (σ : Fin n → PTm m) (r : PTm n) (top : Bool) :
    (signSyntax r top).subst σ = signSyntax (Syn.subst σ r) top := by
  cases top <;> simp [signSyntax,BFm.subst,BFm.lt,BFm.le,subst_imagPositive,subst_imagNegative]

private def binSyntax (J S X U r j : PTm n) (top : Bool) : BFm n :=
  .and (.eq (crossingBit J S X U r) one) (.and (.eq (binIndex r) j) (signSyntax r top))

@[simp] private theorem subst_binSyntax {m : ℕ} (σ : Fin n → PTm m) (J S X U r j : PTm n) (top : Bool) :
    (binSyntax J S X U r j top).subst σ =
      binSyntax (Syn.subst σ J) (Syn.subst σ S) (Syn.subst σ X) (Syn.subst σ U) (Syn.subst σ r) (Syn.subst σ j) top := by
  simp [binSyntax,BFm.subst,subst_crossingBit,subst_binIndex,one]

private def binTemplate (top : Bool) : BFm 6 := binSyntax (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) top

/-- The assigned-bin mask is one exactly for crossed occurrences of the
requested signed absolute bin; the real axis is assigned to the upper bin. -/
def assignedBit (J S X U r j : PTm n) (top : Bool) : PTm n := bit (binTemplate top) ![J,S,X,U,r,j]

@[simp] theorem subst_assignedBit {m : ℕ} (σ : Fin n → PTm m) (J S X U r j : PTm n) (top : Bool) :
    Syn.subst σ (assignedBit J S X U r j top) =
      assignedBit (Syn.subst σ J) (Syn.subst σ S) (Syn.subst σ X) (Syn.subst σ U) (Syn.subst σ r) (Syn.subst σ j) top := by
  rw [assignedBit,bit_subst,assignedBit]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem assigned_bit_iff (J S X U r j : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] Fm.iff (assignedBit J S X U r j top ≐ one)
      ((crossingBit J S X U r ≐ one) ⋏ (binIndex r ≐ j) ⋏
        (if top then le (imagNegative r) (imagPositive r) else lt (imagPositive r) (imagNegative r))) := by
  have spec := bounded_reflection (Γ := Γ) (binTemplate top) ![J,S,X,U,r,j]
  rw [← formula_subst,binTemplate,subst_binSyntax] at spec
  cases top <;> simpa [assignedBit,binTemplate,binSyntax,signSyntax,formula,Syn.subst_var,BFm.le,BFm.lt,lt,le] using spec

def data (J S X U R j : PTm n) : PTm n := pairT (pairT J S) (pairT (pairT X U) (pairT R j))
ipra_subst data

def mask (top : Bool) : PTm 2 :=
  let ds := var 1
  let a := fstT ds
  let b := fstT (sndT ds)
  let c := sndT (sndT ds)
  assignedBit (fstT a) (sndT a) (fstT b) (sndT b) (entry (fstT c) (var 0)) (sndT c) top

theorem mask_at (J S X U R j i : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] inst2 (mask top) i (data J S X U R j) ≐ assignedBit J S X U (entry R i) j top := by
  simp only [mask,inst2,subst_assignedBit,subst_fstT,subst_sndT,subst_entry,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  let a := pairT J S
  let b := pairT X U
  let c := pairT R j
  have px := fst_pair (Γ := Γ) a (pairT b c)
  have rest := snd_pair (Γ := Γ) a (pairT b c)
  have py := rest.fstE
  have pz := rest.sndE
  ipra_congr (assignedBit (var 0) (var 1) (var 2) (var 3) (entry (var 4) (var 6)) (var 5) top : PTm 7)
    with [px.fstE,px.sndE,py.fstE,py.sndE,pz.fstE,pz.sndE,.eqRefl i] using [data,subst_assignedBit]

theorem assigned_binary (J S X U R j : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] binaryMask (mask top) R (data J S X U R j) := by
  refine .allI (.impI ?_)
  let s (t : PTm n) := Syn.shift t
  let i : PTm (n+1) := var 0
  let Δ := lt i (length (s R)) :: Γ.map Fm.shift
  let d := data (s J) (s S) (s X) (s U) (s R) (s j)
  let a := inst2 (mask top) i d
  let b := assignedBit (s J) (s S) (s X) (s U) (entry (s R) i) (s j) top
  have eq : Δ ⊢[PRAAx] a ≐ b := mask_at _ _ _ _ _ _ _ _
  have possible : Δ ⊢[PRAAx] (b ≐ zero) ⋎ (b ≐ one) := LeanProofs.IPRA.Foundations.BoundedSyntax.bit_cases (binTemplate top) _
  have cases : Δ ⊢[PRAAx] (a ≐ zero) ⋎ (a ≐ one) :=
    .orE possible (.orI₁ (eq.wk.eqTrans Prf.hyp0)) (.orI₂ (eq.wk.eqTrans Prf.hyp0))
  simpa only [a,d,s,i,Δ,Syn.shift,subst_data] using cases

/-- Every selected original occurrence provides a root at the tightened
`13/14` radius on its actual signed chart. -/
theorem assigned_tight_radius (J S X U R j : PTm n) (top : Bool)
    (hS : Γ ⊢[PRAAx] le one S) (hX : Γ ⊢[PRAAx] le S (num 4*X)) (hU : Γ ⊢[PRAAx] le U (S*succ J))
    (hc : Γ ⊢[PRAAx] canonicalCoefficients R)
    (strict : Γ ⊢[PRAAx] .all (lt (var 0) (length (Syn.shift R)) ⟶
      (crossingBit (Syn.shift J) (Syn.shift S) (Syn.shift X) (Syn.shift U) (entry (Syn.shift R) (var 0)) ≐ one ⟶
        strictInterior (Syn.shift J) (Syn.shift S) (Syn.shift X) (Syn.shift U) (entry (Syn.shift R) (var 0))))) :
    Γ ⊢[PRAAx] selectedRadiusAt (mask top) R (data J S X U R j) (binCenter J j top) (num 13) (num 14) := by
  refine .allI (.impI (.impI ?_))
  let s (t : PTm n) := Syn.shift t
  let i : PTm (n+1) := var 0
  let r := entry (s R) i
  let d := data (s J) (s S) (s X) (s U) (s R) (s j)
  let Δ := (inst2 (mask top) i d ≐ one) :: lt i (length (s R)) :: Γ.map Fm.shift
  have hit : Δ ⊢[PRAAx] inst2 (mask top) i d ≐ one := Prf.hyp0
  have live : Δ ⊢[PRAAx] lt i (length (s R)) := Prf.hyp1
  have atBin := (assigned_bit_iff (Γ := Δ) (s J) (s S) (s X) (s U) r (s j) top).iffMp
    ((mask_at (s J) (s S) (s X) (s U) (s R) (s j) i top).eqSymm.eqTrans hit)
  have inside := (strict.allOpen.wk.wk.impE live).impE atBin.andE₁
  have rc : Δ ⊢[PRAAx] GaussianRationalHorner.canonical r :=
    canonical_coefficient_at (s R) i (by simpa only [s,Syn.shift,Fm.shift,subst_canonicalCoefficients] using hc.shift.wk.wk) live
  have xl : Δ ⊢[PRAAx] le (s S) (num 4*s X) := by
    have ht : Δ ⊢[PRAAx] le (s S) (s (num 4*X)) := (Order.shift_le hX).wk.wk
    simpa only [s,Syn.shift,PTm.subst_mul,PTm.subst_num] using ht
  have up : Δ ⊢[PRAAx] le (s U) (s S*succ (s J)) := by
    have ht : Δ ⊢[PRAAx] le (s U) (s (S*succ J)) := (Order.shift_le hU).wk.wk
    simpa only [s,Syn.shift,PTm.subst_mul,PTm.subst_succ] using ht
  have sign : Δ ⊢[PRAAx] if top then le (imagNegative r) (imagPositive r) else le (imagPositive r) (imagNegative r) := by
    cases top
    · exact le_of_lt atBin.andE₂.andE₂
    · exact atBin.andE₂.andE₂
  have radius := assigned_normalized_bin_radius (s J) (s S) (s X) (s U) r top
    (Order.shift_one_le hS).wk.wk xl up inside rc sign
  have centerEq : Δ ⊢[PRAAx] RetainedHorizontalWideChart.binCenter (s J) (binIndex r) top ≐ binCenter (s J) (s j) top := by
    ipra_congr (binCenter (var 0) (var 1) top : PTm 2) with [.eqRefl _,atBin.andE₂.andE₁]
      using [RetainedHorizontalWideChart.subst_binCenter]
  have normEq : Δ ⊢[PRAAx] RetainedLeftBinDiskCount.normalizedRoot (binCenter (s J) (binIndex r) top) r ≐
      RetainedLeftBinDiskCount.normalizedRoot (binCenter (s J) (s j) top) r := by
    ipra_congr (RetainedLeftBinDiskCount.normalizedRoot (var 0) (var 1) : PTm 2)
      with [centerEq,.eqRefl r] using [RetainedLeftBinDiskCount.subst_normalizedRoot]
  simpa only [d,r,s,i,Δ,Syn.shift,subst_data,RetainedHorizontalWideChart.subst_binCenter,PTm.subst_num] using
    GaussianRationalReciprocal.bound_congr normEq (.eqRefl _) (.eqRefl _) radius

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCrossedRootBinMask
