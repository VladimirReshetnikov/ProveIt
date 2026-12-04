import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedCenteredRadiusMark
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftBinMask

/-! Compute the original candidate radius at every signed bin. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftComputedBinMask

open_ipra
open LeanProofs.IPRA.Foundations.BoundedSyntax (lt_bit_cases lt_bit_one_iff)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open RetainedCenteredRadiusMark
  (radiusMarkAt subst_radiusMarkAt distanceSquareAt radiusSquareAt radius_mark_at_in_range radius_mark_at_away)
open RetainedHorizontalWideChart (binCenter subst_binCenter)
open RetainedLeftBinMask (diskBit radiusTableInRange)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def radiusBody (top : Bool) : PTm 2 :=
  radiusMarkAt (binCenter (fstT (var 1)) (var 0) top) (sndT (var 1))

def radiusTable (J R : PTm n) (top : Bool) : PTm n :=
  sequence (radiusBody top) (succ J) (pairT J R)

ipra_subst radiusTable [subst_sequence]

/-- Every live table entry is the original bounded radius search at
that bin's center and the same returned root table. -/
theorem radius_at (J R j : PTm n) (top : Bool) (hj : Γ ⊢[PRAAx] lt j (succ J)) :
    Γ ⊢[PRAAx] entry (radiusTable J R top) j ≐ radiusMarkAt (binCenter J j top) R := by
  refine (sequence_decode (radiusBody top) hj).eqTrans ?_
  simp only [radiusBody,inst2,subst_radiusMarkAt,subst_binCenter,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (radiusMarkAt (binCenter (var 0) (var 2) top) (var 1) : PTm 3)
    with [fst_pair J R,snd_pair J R,.eqRefl j] using [subst_radiusMarkAt,subst_binCenter]

theorem radius_table_in_range (J R : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] radiusTableInRange J R (radiusTable J R top) := by
  refine .allI (.impI ?_)
  let s (t : PTm n) := Syn.shift t
  let j : PTm (n+1) := var 0
  let Δ := lt j (succ (s J)) :: Γ.map Fm.shift
  have hj : Δ ⊢[PRAAx] lt j (succ (s J)) := Prf.hyp0
  have e := radius_at (s J) (s R) j top hj
  have paid := le_congr e.eqSymm (.eqRefl _) (radius_mark_at_in_range (binCenter (s J) j top) (s R))
  simpa only [s,j,Δ,Syn.shift,subst_radiusTable] using paid

/-- The computed radius assigns every original occurrence to its
strictly inside or strictly outside part. -/
theorem computed_partition_at (c R i : PTm n) (hi : Γ ⊢[PRAAx] lt i (length R)) :
    let r := entry R i
    let a := radiusMarkAt c R
    let D := distanceSquareAt c R r
    let S := radiusSquareAt c R a r
    Γ ⊢[PRAAx] (diskBit R c a r ≐ one ⋏ lt D S) ⋎ (diskBit R c a r ≐ zero ⋏ lt S D) := by
  intro r a D S
  have reflect : Γ ⊢[PRAAx] Fm.iff (diskBit R c a r ≐ one) (lt D S) := lt_bit_one_iff _ _
  have noBoundary := radius_mark_at_away c R i hi
  refine .orE (lt_or_le D S) (.orI₁ (.andI (reflect.wk.iffMpr Prf.hyp0) Prf.hyp0)) ?_
  let Δ := le S D :: Γ
  have neq : Δ ⊢[PRAAx] neg (S ≐ D) := .impI (noBoundary.wk.wk.impE Prf.hyp0.eqSymm)
  have outside := Order.lt_of_le_of_ne (Prf.hyp0 : Δ ⊢[PRAAx] le S D) neq
  refine .orE (lt_bit_cases D S) (.orI₂ (.andI Prf.hyp0 outside.wk)) ?_
  have inside : (diskBit R c a r ≐ one) :: Δ ⊢[PRAAx] lt D S := reflect.wk.wk.iffMp Prf.hyp0
  exact le_lt_absurd _ (le_of_lt inside) outside.wk

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftComputedBinMask
