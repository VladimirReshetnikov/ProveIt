import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedPrimePowerIndexBijection
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalPartialReindex

/-! Active dense prime powers and the original compact cutoff have
exactly the same bounded Gaussian weight sums. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrimePowerDenseReindex

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open GaussianRationalHorner (qzero subst_qzero)
open GaussianRationalFiniteSum (sum)
open GaussianTranslatedNonconstant (recode recode_eq recode_congr)
open GaussianRationalSyntheticDivision (qzero_canonical)
open GaussianRationalPartialReindex (crossed rowSupport columnSupport partial_reindex_sum)
open PrimePowerCutoffTable (retainedCount cutoffTable shift_retainedCount shift_cutoffTable)
open RetainedPrimePowerCoefficients (base subst_base indicator subst_indicator)
open RetainedPrimePowerIndexBijection (densePosition subst_densePosition dense_active_at dense_inactive_at
  compact_row_roundtrip crossed_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def inputs (y R z : PTm n) : PTm n := pairT y (pairT R z)

ipra_subst inputs [subst_pairT]

private theorem shift_inputs (y z : PTm n) :
    Syn.shift (inputs y (cutoffTable y) z) = inputs (Syn.shift y) (cutoffTable (Syn.shift y)) (Syn.shift z) := by
  rw [show Syn.shift (inputs y (cutoffTable y) z) = inputs (Syn.shift y) (Syn.shift (cutoffTable y)) (Syn.shift z) by
    simp only [Syn.shift,subst_inputs],shift_cutoffTable]

private def denseValue (f : PTm 3) (k z : PTm n) : PTm n := sel (indicator k) (inst3 f (base k) k z) qzero

ipra_subst denseValue [sel,subst_indicator,subst_inst3,subst_base,subst_qzero]

def denseBody (f : PTm 3) : PTm 2 := denseValue f (var 0) (sndT (sndT (var 1)))

def compactBody (f : PTm 3) : PTm 2 :=
  let s := sndT (var 1)
  let r := entry (fstT s) (var 0)
  inst3 f (fstT r) (sndT r) (sndT s)

private def forwardBody : PTm 2 := densePosition (fstT (var 1)) (var 0)

private def reverseBody : PTm 2 := sndT (entry (fstT (sndT (var 1))) (var 0))

theorem dense_body_at (f : PTm 3) (y R z k : PTm n) :
    Γ ⊢[PRAAx] inst2 (denseBody f) k (inputs y R z) ≐ sel (indicator k) (inst3 f (base k) k z) qzero := by
  let x := inputs y R z
  have tail : Γ ⊢[PRAAx] sndT x ≐ pairT R z := snd_pair _ _
  simp only [inst2,denseBody,subst_denseValue,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  change Γ ⊢[PRAAx] denseValue f k (sndT (sndT x)) ≐ denseValue f k z
  ipra_congr (denseValue f (var 0) (var 1) : PTm 2) with [.eqRefl k,(congrSnd tail).eqTrans (snd_pair _ _)]
    using [subst_denseValue]

theorem compact_body_at (f : PTm 3) (y R z i : PTm n) :
    let r := entry R i
    Γ ⊢[PRAAx] inst2 (compactBody f) i (inputs y R z) ≐ inst3 f (fstT r) (sndT r) z := by
  let x := inputs y R z
  have tail : Γ ⊢[PRAAx] sndT x ≐ pairT R z := snd_pair _ _
  have er : Γ ⊢[PRAAx] entry (fstT (sndT x)) i ≐ entry R i := by
    ipra_congr (entry (var 0) (var 1) : PTm 2) with [(congrFst tail).eqTrans (fst_pair _ _),.eqRefl i] using [subst_entry]
  simp only [inst2,compactBody,subst_inst3,subst_entry,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  exact congrInst3 f (congrFst er) (congrSnd er) ((congrSnd tail).eqTrans (snd_pair _ _))

private theorem forward_at (y R z k : PTm n) :
    Γ ⊢[PRAAx] inst2 forwardBody k (inputs y R z) ≐ densePosition y k := by
  let x := inputs y R z
  have h : Γ ⊢[PRAAx] fstT x ≐ y := fst_pair _ _
  simp only [inst2,forwardBody,subst_densePosition,subst_fstT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (densePosition (var 0) (var 1) : PTm 2) with [h,.eqRefl k] using [subst_densePosition]

private theorem reverse_at (y R z i : PTm n) :
    Γ ⊢[PRAAx] inst2 reverseBody i (inputs y R z) ≐ sndT (entry R i) := by
  let x := inputs y R z
  have tail : Γ ⊢[PRAAx] sndT x ≐ pairT R z := snd_pair _ _
  have er : Γ ⊢[PRAAx] entry (fstT (sndT x)) i ≐ entry R i := by
    ipra_congr (entry (var 0) (var 1) : PTm 2) with [(congrFst tail).eqTrans (fst_pair _ _),.eqRefl i] using [subst_entry]
  simp only [inst2,reverseBody,subst_entry,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact congrSnd er

private theorem maps_at (y z k i : PTm n) (hk : Γ ⊢[PRAAx] lt k (succ y))
    (hi : Γ ⊢[PRAAx] lt i (retainedCount y)) :
    let x := inputs y (cutoffTable y) z
    Γ ⊢[PRAAx] Fm.iff (inst2 forwardBody k x ≐ i) (inst2 reverseBody i x ≐ k) := by
  have F := forward_at (Γ := Γ) y (cutoffTable y) z k
  have R := reverse_at (Γ := Γ) y (cutoffTable y) z i
  have h := crossed_at y k i (LeanProofs.IPRA.Order.le_of_lt_succ hk) hi
  exact .iffI (.impI (R.wk.eqTrans (h.wk.iffMp (F.wk.eqSymm.eqTrans Prf.hyp0))))
    (.impI (F.wk.eqTrans (h.wk.iffMpr (R.wk.eqSymm.eqTrans Prf.hyp0))))

private theorem maps_crossed (y z : PTm n) :
    Γ ⊢[PRAAx] crossed forwardBody reverseBody (succ y) (retainedCount y) (inputs y (cutoffTable y) z) := by
  refine .allI (.impI (.allI (.impI ?_)))
  let sh (x : PTm n) := Syn.shift (Syn.shift x)
  let y' := sh y
  let z' := sh z
  let k : PTm (n+2) := Syn.shift (var 0 : PTm (n+1))
  let i : PTm (n+2) := var 0
  let L := lt (var 0) (Syn.shift (succ y))
  let Δ := lt i (retainedCount y') :: (L :: Γ.map Fm.shift).map Fm.shift
  have hk : Δ ⊢[PRAAx] lt k (succ y') := by
    have out : Δ ⊢[PRAAx] lt k (sh (succ y)) :=
      (LeanProofs.IPRA.Order.shift_lt (show L :: Γ.map Fm.shift ⊢[PRAAx] L from Prf.hyp0)).wk
    simpa only [y',sh,Syn.shift,PTm.subst_succ] using out
  have hi : Δ ⊢[PRAAx] lt i (retainedCount y') := Prf.hyp0
  have out := maps_at y' z' k i hk hi
  simpa only [Δ,i,k,L,y',z',sh,shift_inputs,shift_retainedCount,List.map_cons] using out

private theorem dense_off (f : PTm 3) (y z k : PTm n) (hk : Γ ⊢[PRAAx] lt k (succ y))
    (hm : Γ ⊢[PRAAx] le (retainedCount y) (inst2 forwardBody k (inputs y (cutoffTable y) z))) :
    Γ ⊢[PRAAx] recode (inst2 (denseBody f) k (inputs y (cutoffTable y) z)) ≐ qzero := by
  have cases : Γ ⊢[PRAAx] (indicator k ≐ zero) ⋎ (indicator k ≐ one) := by
    unfold indicator
    exact LeanProofs.IPRA.Foundations.BoundedSyntax.bit_cases _ _
  refine .orE cases ?_ ?_
  · exact (recode_congr ((dense_body_at f y (cutoffTable y) z k).eqTrans (sel_zero Prf.hyp0))).eqTrans
      (recode_eq qzero qzero_canonical)
  · have h : (indicator k ≐ one) :: Γ ⊢[PRAAx] lt (densePosition y k) (retainedCount y) :=
      (dense_active_at y k (LeanProofs.IPRA.Order.le_of_lt_succ hk.wk) Prf.hyp0).andE₁
    exact le_lt_absurd _ (le_congr (.eqRefl _) (forward_at y (cutoffTable y) z k) hm.wk) h

private theorem dense_support (f : PTm 3) (y z : PTm n) :
    Γ ⊢[PRAAx] rowSupport (denseBody f) forwardBody (succ y) (retainedCount y) (inputs y (cutoffTable y) z) := by
  refine .allI (.impI (.impI ?_))
  let y' := Syn.shift y
  let z' := Syn.shift z
  let k : PTm (n+1) := var 0
  let x := inputs y' (cutoffTable y') z'
  let Δ := le (retainedCount y') (inst2 forwardBody k x) :: lt k (succ y') :: Γ.map Fm.shift
  have hk : Δ ⊢[PRAAx] lt k (succ y') := Prf.hyp1
  have hm : Δ ⊢[PRAAx] le (retainedCount y') (inst2 forwardBody k x) := Prf.hyp0
  have out := dense_off f y' z' k hk hm
  have hY : Syn.shift (succ y) = succ y' := by simp only [y',Syn.shift,PTm.subst_succ]
  simpa only [Δ,x,k,y',z',shift_retainedCount,shift_inputs,hY] using out

private theorem compact_read (f : PTm 3) (y z i : PTm n) (hi : Γ ⊢[PRAAx] lt i (retainedCount y)) :
    let x := inputs y (cutoffTable y) z
    let k := inst2 reverseBody i x
    Γ ⊢[PRAAx] lt k (succ y) ⋏ inst2 (denseBody f) k x ≐ inst2 (compactBody f) i x := by
  let R := cutoffTable y
  let x := inputs y R z
  let k := inst2 reverseBody i x
  let u := sndT (entry R i)
  have eq : Γ ⊢[PRAAx] k ≐ u := reverse_at y R z i
  have h := compact_row_roundtrip y i hi
  have kpos := lt_congr eq.eqSymm (.eqRefl _) (Common.lt_succ_of_le h.andE₁)
  have v := (dense_body_at f y R z u).eqTrans
    ((sel_one h.andE₂.andE₁).eqTrans (congrInst3 f h.andE₂.andE₂.andE₂ (.eqRefl _) (.eqRefl _)))
  exact .andI kpos ((congrInst2 (denseBody f) eq (.eqRefl _)).eqTrans (v.eqTrans (compact_body_at f y R z i).eqSymm))

private theorem compact_support (f : PTm 3) (y z : PTm n) :
    Γ ⊢[PRAAx] columnSupport (denseBody f) (compactBody f) reverseBody (succ y) (retainedCount y)
      (inputs y (cutoffTable y) z) := by
  refine .allI (.impI ?_)
  let y' := Syn.shift y
  let z' := Syn.shift z
  let i : PTm (n+1) := var 0
  let x := inputs y' (cutoffTable y') z'
  let k := inst2 reverseBody i x
  let Δ := lt i (retainedCount y') :: Γ.map Fm.shift
  have h := compact_read (Γ := Δ) f y' z' i Prf.hyp0
  have out : Δ ⊢[PRAAx] (lt k (succ y') ⟶ recode (inst2 (denseBody f) k x) ≐ recode (inst2 (compactBody f) i x)) ⋏
      (le (succ y') k ⟶ recode (inst2 (compactBody f) i x) ≐ qzero) :=
    .andI (.impI (recode_congr h.andE₂.wk)) (.impI (le_lt_absurd _ Prf.hyp0 h.andE₁.wk))
  have hY : Syn.shift (succ y) = succ y' := by simp only [y',Syn.shift,PTm.subst_succ]
  simpa only [Δ,x,i,k,y',z',shift_inputs,shift_retainedCount,hY] using out

/-- Exact sparse/dense equality for the full original prime-power
cutoff with any Gaussian body of the prime base and prime power. -/
theorem dense_eq_compact (f : PTm 3) (y z : PTm n) :
    let x := inputs y (cutoffTable y) z
    Γ ⊢[PRAAx] sum (denseBody f) (succ y) x ≐ sum (compactBody f) (retainedCount y) x :=
  partial_reindex_sum (denseBody f) (compactBody f) forwardBody reverseBody (succ y) (retainedCount y)
    (inputs y (cutoffTable y) z) (maps_crossed y z) (dense_support f y z) (compact_support f y z)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrimePowerDenseReindex
