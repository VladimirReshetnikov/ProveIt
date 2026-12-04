import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Averages.RetainedPrimePowerCutoffAgreement
import IPRADerivations.Foundations.GuardedTotalization

/-! Exact index maps between the dense prime-power coefficient cutoff
and the comparator's original compact cutoff rows. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrimePowerIndexBijection

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (pair_eta)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (val_pw)
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (congrVal)
open PrimePowerCutoffTable (baseAt exponentAt powerAt scanBound retainedIndices retainedCount retainedPosition
  subst_retainedPosition cutoffTable cutoff_retained cutoff_table_row cutoff_position_of_entry)
open RetainedPrimePowerCoefficients (base exponent indicator subst_base subst_exponent subst_indicator base_at_power indicator_at_power)
open RetainedPrimePowerCutoffAgreement (active_position_at_cutoff)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Position in the original compact list, with its length as the absent
row marker. -/
def densePosition (y k : PTm n) : PTm n :=
  sel (indicator k) (retainedPosition y (base k*succ y+exponent k)) (retainedCount y)

ipra_subst densePosition [sel,subst_indicator,subst_retainedPosition,subst_base,subst_exponent,retainedCount,
  scanBound,LeanProofs.IPRA.Foundations.FilteredEnumerationCode.subst_count,subst_ap2]

/-- Every dense active term points to the same power and base on the
original retained table. -/
theorem dense_active_at (y k : PTm n) (hk : Γ ⊢[PRAAx] le k y) (hon : Γ ⊢[PRAAx] indicator k ≐ one) :
    let i := densePosition y k
    Γ ⊢[PRAAx] lt i (retainedCount y) ⋏ entry (cutoffTable y) i ≐ pairT (base k) k := by
  have e : Γ ⊢[PRAAx] densePosition y k ≐ retainedPosition y (base k*succ y+exponent k) := sel_one hon
  have h := active_position_at_cutoff y k hk hon
  exact .andI (lt_congr e.eqSymm (.eqRefl _) h.andE₁) ((entry_congr (.eqRefl _) e).eqTrans h.andE₂)

theorem dense_inactive_at (y k : PTm n) (hoff : Γ ⊢[PRAAx] indicator k ≐ zero) :
    Γ ⊢[PRAAx] densePosition y k ≐ retainedCount y := sel_zero hoff

/-- Reading a live compact row gives an active original dense index and
returns to that very compact position. -/
theorem compact_row_roundtrip (y i : PTm n) (hi : Γ ⊢[PRAAx] lt i (retainedCount y)) :
    let row := entry (cutoffTable y) i
    let k := sndT row
    Γ ⊢[PRAAx] le k y ⋏ (indicator k ≐ one) ⋏
      (densePosition y k ≐ i) ⋏ (base k ≐ fstT row) := by
  let row := entry (cutoffTable y) i
  let k := sndT row
  let j := entry (retainedIndices y) i
  let b := baseAt y j
  let e := exponentAt y j
  let v := powerAt y j
  have h := cutoff_retained y i hi
  have read := cutoff_table_row y i hi
  have kp : Γ ⊢[PRAAx] k ≐ v := (congrSnd read).eqTrans (snd_pair b v)
  have b0 : Γ ⊢[PRAAx] base k ≐ base v := by
    ipra_congr (base (var 0) : PTm 1) with [kp] using [subst_base]
  have bk := b0.eqTrans (base_at_power b e h.andE₁ h.andE₂.andE₁)
  have ek : Γ ⊢[PRAAx] exponent k ≐ e := (congrVal bk kp).eqTrans (val_pw e h.andE₁.andE₁)
  have i0 : Γ ⊢[PRAAx] indicator k ≐ indicator v := by
    ipra_congr (indicator (var 0) : PTm 1) with [kp] using [subst_indicator]
  have on := i0.eqTrans (indicator_at_power b e h.andE₁ h.andE₂.andE₁)
  have enc : Γ ⊢[PRAAx] base k*succ y+exponent k ≐ j :=
    (congrAdd (congrMul bk (.eqRefl _)) ek).eqTrans
      (pair_eta (Common.pos_of_succ (.eqRefl (succ y))) j).eqSymm
  have pe : Γ ⊢[PRAAx] retainedPosition y (base k*succ y+exponent k) ≐ retainedPosition y j := by
    ipra_congr (retainedPosition (var 0) (var 1) : PTm 2) with [.eqRefl y,enc] using [subst_retainedPosition]
  have res : Γ ⊢[PRAAx] densePosition y k ≐ i := (sel_one on).eqTrans (pe.eqTrans (cutoff_position_of_entry y i hi))
  exact .andI (le_congr kp.eqSymm (.eqRefl _) h.andE₂.andE₂) (.andI on
    (.andI res (bk.eqTrans ((congrFst read).eqTrans (fst_pair b v)).eqSymm)))

/-- The two maps present the crossed equations for the actual dense and
compact finite Gaussian sums. -/
theorem crossed_at (y k i : PTm n) (hk : Γ ⊢[PRAAx] le k y) (hi : Γ ⊢[PRAAx] lt i (retainedCount y)) :
    Γ ⊢[PRAAx] Fm.iff (densePosition y k ≐ i) (sndT (entry (cutoffTable y) i) ≐ k) := by
  let j := densePosition y k
  let v := sndT (entry (cutoffTable y) i)
  refine .iffI (.impI ?_) (.impI ?_)
  · let Δ := (j ≐ i) :: Γ
    have pe : Δ ⊢[PRAAx] j ≐ i := Prf.hyp0
    have cases : Δ ⊢[PRAAx] (indicator k ≐ zero) ⋎ (indicator k ≐ one) := by
      unfold indicator
      exact LeanProofs.IPRA.Foundations.BoundedSyntax.bit_cases _ _
    refine .orE cases ?_ ?_
    · have bad := (dense_inactive_at y k Prf.hyp0).eqSymm.eqTrans pe.wk
      exact lt_irrefl i _ (lt_congr (.eqRefl i) bad hi.wk.wk)
    · have h : (indicator k ≐ one) :: Δ ⊢[PRAAx] entry (cutoffTable y) j ≐ pairT (base k) k :=
        (dense_active_at y k hk.wk.wk Prf.hyp0).andE₂
      exact (congrSnd ((entry_congr (.eqRefl _) pe.wk).eqSymm.eqTrans h)).eqTrans (snd_pair _ _)
  · let Δ := (v ≐ k) :: Γ
    have e : Δ ⊢[PRAAx] v ≐ k := Prf.hyp0
    have he : Δ ⊢[PRAAx] densePosition y k ≐ densePosition y v := by
      ipra_congr (densePosition (var 0) (var 1) : PTm 2) with [.eqRefl y,e.eqSymm] using [subst_densePosition]
    exact he.eqTrans (compact_row_roundtrip y i hi.wk).andE₂.andE₂.andE₁

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrimePowerIndexBijection
