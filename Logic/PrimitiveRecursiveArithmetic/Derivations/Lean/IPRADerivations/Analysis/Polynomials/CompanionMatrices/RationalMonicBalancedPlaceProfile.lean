import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicPlaceBudget
import IPRADerivations.Foundations.LatticeCount
import IPRADerivations.Foundations.SequenceComposition

/-!
# Generate a finite diagonal profile from signed place rows

For a row with ramification e, residue degree f and signed exponent
a-b, use e*f entries. The positive part gives every entry a/e with an
extra one in the first f*(a mod e) slots. The negative part uses the
same construction with b. The exact sum is f*(a-b), also for negative
or zero valuations. A measured append fold assembles all rows.

The finite-place comparison still checks the resulting diagonal
presentation against the actual monic multiplication matrix and its
two integral inverse witnesses.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.Analysis.RationalMonicBalancedPlaceProfile

open_ipra
open RationalMonicPlaceBudget
  (ramification residue valuation degree degreeBody exponent exponentBody localBound norm_place_budget
   subst_degree)
open RationalMonicPlaceProfile (profileCheck exponentSum)
open RationalMonicPlaceIntegralCertificate (unitCertificate)
open RationalMonicScalarNorm (norm multiplicationMatrix)
open RationalPrimeValuation (value)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (le_mul_mono)
open LeanProofs.IPRA.Foundations.LatticeCount (icB icS exact_count)
open LeanProofs.IPRA.Foundations.MasterCertificate
  (entry sequence sequence_length sequence_decode subst_entry subst_sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition
  (length append append_length append_left append_right entry_congr empty empty_length subst_length
   fold fold_succ fold_zero subst_fold block)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def shareBody : PTm 2 := mixB (var 1 : PTm 2) icB

private def shareData (e f a : PTm n) : PTm n :=
  pairT (quo a e) (pairT zero (f * rem a e))
ipra_subst shareData

private theorem shares_total (e f a : PTm n) (he : Γ ⊢[PRAAx] le one e) :
    Γ ⊢[PRAAx] ap2 (sumF shareBody) (e * f) (shareData e f a) ≐ f * a := by
  let r := rem a e
  let q := quo a e
  have div := div_mod_at (x := a) (Common.pos_of_one_le he)
  have hle : Γ ⊢[PRAAx] le (f * r) (e * f) :=
    le_congr (.eqRefl _) (mul_comm e f).eqSymm (le_mul_mono (le_refl f) (le_of_lt div.andE₂))
  have count : Γ ⊢[PRAAx] icS (e * f) zero (f * r) ≐ f * r :=
    (exact_count _ _ _ hle).eqTrans (monus_zero _)
  refine (sum_mix (var 1) icB _ q _).eqTrans
    ((congrAdd (sum_const_param _ _) count).eqTrans ?_)
  ipra_lc [q,r] -(𝔞 f) * natEq div.andE₁

private def localWidth (R : PTm n) : PTm n := fstT R * fstT (sndT R)
private def localSide (posit : Bool) (R : PTm n) : PTm n :=
  if posit then fstT (sndT (sndT R)) else sndT (sndT (sndT R))
private def project (posit : Bool) (u : PTm n) : PTm n := if posit then fstT u else sndT u
private def share (posit : Bool) (R i : PTm n) : PTm n :=
  inst2 shareBody i (shareData (fstT R) (fstT (sndT R)) (localSide posit R))

ipra_subst localWidth
@[simp] private theorem subst_localSide {m : ℕ} (σ : Fin n → PTm m) (posit : Bool) (R : PTm n) :
    Syn.subst σ (localSide posit R) = localSide posit (Syn.subst σ R) := by
  cases posit <;> simp [localSide]
@[simp] private theorem subst_project {m : ℕ} (σ : Fin n → PTm m) (posit : Bool) (R : PTm n) :
    Syn.subst σ (project posit R) = project posit (Syn.subst σ R) := by
  cases posit <;> simp [project]
ipra_subst share [subst_inst2]

private theorem project_congr {a b : PTm n} (posit : Bool) (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] project posit a ≐ project posit b := by
  cases posit
  · exact congrSnd h
  · exact congrFst h

private def slotBody : PTm 2 := pairT (share true (var 1) (var 0)) (share false (var 1) (var 0))

private def localBlock (R : PTm n) : PTm n := sequence slotBody (localWidth R) R
ipra_subst localBlock

private theorem slot_project (posit : Bool) (R i : PTm n) :
    Γ ⊢[PRAAx] project posit (inst2 slotBody i R) ≐ share posit R i := by
  simp only [inst2,slotBody,subst_pairT,subst_share,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  cases posit
  · exact snd_pair _ _
  · exact fst_pair _ _

private theorem local_lookup (posit : Bool) (R i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (localWidth R)) :
    Γ ⊢[PRAAx] project posit (entry (localBlock R) i) ≐ share posit R i :=
  (project_congr posit (sequence_decode slotBody hi)).eqTrans (slot_project posit R i)

private def componentBody (posit : Bool) : PTm 2 := project posit (entry (var 1) (var 0))
private def componentSum (posit : Bool) (E : PTm n) : PTm n :=
  ap2 (sumF (componentBody posit)) (length E) E
ipra_subst componentSum

@[simp] private theorem component_at (posit : Bool) (i E : PTm n) :
    inst2 (componentBody posit) i E = project posit (entry E i) := by
  simp only [componentBody,inst2,subst_project,subst_entry,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

private theorem component_congr (posit : Bool) {E E' : PTm n} (h : Γ ⊢[PRAAx] E ≐ E') :
    Γ ⊢[PRAAx] componentSum posit E ≐ componentSum posit E' :=
  congrAp2 (sumF (componentBody posit)) (congrFst h) h

private theorem component_append (posit : Bool) (A B : PTm n) :
    Γ ⊢[PRAAx] componentSum posit (append A B) ≐ componentSum posit A + componentSum posit B := by
  let T := componentBody posit
  refine (congrAp2 (sumF T) (append_length A B) (.eqRefl _)).eqTrans
    ((sum_split T (length A) (length B) (append A B)).eqTrans (congrAdd ?_ ?_))
  · refine sum_congr_bounded T T _ _ _ (.allI (.impI ?_))
    rw [component_at, component_at]
    simpa only [Syn.shift,Foundations.SequenceComposition.subst_append,subst_length] using
      project_congr posit (append_left (a := Syn.shift A) (b := Syn.shift B) (i := var 0) Prf.hyp0)
  · refine sum_congr_bounded (offB T) T _ _ _ (.allI (.impI ?_))
    rw [inst2_offB, component_at, component_at]
    let A' := Syn.shift A
    let B' := Syn.shift B
    let i : PTm (n+1) := var 0
    let Δ := lt i (Syn.shift (length B)) :: Γ.map Fm.shift
    have hi : Δ ⊢[PRAAx] lt i (length B') := by
      simpa only [Δ,B',i,Syn.shift,subst_length] using (Prf.hyp0 : Δ ⊢[PRAAx] _)
    have hpart : Δ ⊢[PRAAx]
        entry (sndT (pairT (length A') (append A' B'))) (fstT (pairT (length A') (append A' B')) + i) ≐
          entry B' i :=
      (entry_congr (snd_pair _ _) (congrAdd (fst_pair _ _) (.eqRefl _))).eqTrans (append_right hi)
    simpa only [Δ,A',B',i,Syn.shift,subst_pairT,subst_length,Foundations.SequenceComposition.subst_append] using
      project_congr posit hpart

private theorem local_component_sum (posit : Bool) (R : PTm n) (he : Γ ⊢[PRAAx] le one (fstT R)) :
    Γ ⊢[PRAAx] componentSum posit (localBlock R) ≐ fstT (sndT R) * localSide posit R := by
  refine (congrAp2 (sumF (componentBody posit)) (sequence_length _ _ _) (.eqRefl _)).eqTrans ?_
  refine (sum_congr_bounded (componentBody posit) shareBody _ _ _ (.allI (.impI ?_))).eqTrans
    (shares_total (fstT R) (fstT (sndT R)) (localSide posit R) he)
  rw [component_at]
  simpa only [Syn.shift,subst_localBlock,subst_localWidth,share,subst_shareData,subst_fstT,subst_sndT,
    subst_localSide] using local_lookup posit (Syn.shift R) (var 0) (by
      simpa only [Syn.shift,subst_localWidth] using (Prf.hyp0 :
        lt (var 0) (Syn.shift (localWidth R)) :: Γ.map Fm.shift ⊢[PRAAx] _))

private def inner : PR 2 := PTm.toPR (localBlock (var 0) : PTm 2)

/-- Assemble the literal degree-sized blocks in the order of the given
place rows. -/
def profile (L N : PTm n) : PTm n := fold inner L zero N
ipra_subst profile

private theorem block_at (L i : PTm n) : Γ ⊢[PRAAx] block inner L zero i ≐ localBlock (entry L i) := by
  simpa only [inner,block,ap2,subst_localBlock,Syn.subst_var,Matrix.cons_val_zero] using
    toPR_eq (Γ := Γ) (localBlock (var 0) : PTm 2) ![entry L i,zero]

private theorem profile_succ (L i : PTm n) :
    Γ ⊢[PRAAx] profile L (succ i) ≐ append (profile L i) (localBlock (entry L i)) := by
  refine (fold_succ inner L zero i).eqTrans ?_
  ipra_congr (append (var 0) (var 1) : PTm 2) with [.eqRefl (profile L i),block_at L i] using
    [Foundations.SequenceComposition.subst_append,profile]

theorem profile_length (L N : PTm n) : Γ ⊢[PRAAx] length (profile L N) ≐ degree L N := by
  have all : Γ ⊢[PRAAx] .all (length (profile (Syn.shift L) (var 0)) ≐ degree (Syn.shift L) (var 0)) := by
    ipra_qfind (by trivial) [subst_length,subst_profile,subst_degree]
    · exact ((congrFst (fold_zero inner L zero)).eqTrans empty_length).eqTrans (sum_zero degreeBody L).eqSymm
    · let L' := Syn.shift L
      let i : PTm (n+1) := var 0
      let Δ := (length (profile L' i) ≐ degree L' i) :: Γ.map Fm.shift
      have previous : Δ ⊢[PRAAx] length (profile L' i) ≐ degree L' i := Prf.hyp0
      have ht : inst2 degreeBody i L' = localWidth (entry L' i) := by
        simp only [degreeBody,inst2,PTm.subst_mul,RationalMonicPlaceBudget.subst_ramification,
          RationalMonicPlaceBudget.subst_residue,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,
          ramification,residue,localWidth,subst_entry,subst_fstT,subst_sndT]
      have next : Δ ⊢[PRAAx] degree L' (succ i) ≐ degree L' i + localWidth (entry L' i) := by
        simpa only [degree,ht] using sum_succ' (Γ := Δ) degreeBody i L'
      exact ((congrFst (profile_succ L' i)).eqTrans (append_length _ _)).eqTrans
        ((congrAdd previous (sequence_length _ _ _)).eqTrans next.eqSymm)
  ipra_simpa_inst [Fm.subst_eq,subst_length,subst_profile,subst_degree] using all.allE N

def positiveRamification (L N : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶ le one (ramification (Syn.shift L) (var 0)))
ipra_subst positiveRamification [RationalMonicPlaceBudget.subst_ramification,Syn.subst_shift,Syn.shift_subst]

private theorem ramification_at (L N i : PTm n) (h : Γ ⊢[PRAAx] positiveRamification L N)
    (hi : Γ ⊢[PRAAx] lt i N) : Γ ⊢[PRAAx] le one (ramification L i) := by
  have check : Γ ⊢[PRAAx] lt i N ⟶ le one (ramification L i) := by
    ipra_simpa_inst [Fm.subst_imp,subst_lt,subst_le,PTm.subst_succ,PTm.subst_zero,RationalMonicPlaceBudget.subst_ramification] using h.allE i
  exact .impE check hi

private def sideBody (posit : Bool) : PTm 2 :=
  if posit then exponentBody.pos else exponentBody.neg

private theorem side_body_at (posit : Bool) (L i : PTm n) :
    inst2 (sideBody posit) i L = residue L i * localSide posit (entry L i) := by
  cases posit <;> simp [sideBody,exponentBody,inst2,valuation,localSide,subst_entry]

private theorem component_profile_sum (posit : Bool) (L N : PTm n)
    (he : Γ ⊢[PRAAx] positiveRamification L N) :
    Γ ⊢[PRAAx] componentSum posit (profile L N) ≐ ap2 (sumF (sideBody posit)) N L := by
  let f := sideBody posit
  have all : Γ ⊢[PRAAx] .all (le (var 0) (Syn.shift N) ⟶
      componentSum posit (profile (Syn.shift L) (var 0)) ≐ ap2 (sumF f) (var 0) (Syn.shift L)) := by
    ipra_qfind (⟨le_QF _ _,trivial⟩) [subst_le,subst_componentSum,subst_profile,subst_ap2]
    · refine .impI ((component_congr posit (fold_zero inner L zero)).eqTrans ?_)
      exact ((congrAp2 (sumF (componentBody posit)) empty_length (.eqRefl _)).eqTrans (sum_zero _ _)).eqTrans
        (sum_zero f L).eqSymm
    · refine .impI ?_
      let L' := Syn.shift L
      let N' := Syn.shift N
      let i : PTm (n+1) := var 0
      let Δ := le (succ i) N' :: (le i N' ⟶ componentSum posit (profile L' i) ≐
        ap2 (sumF f) i L') :: Γ.map Fm.shift
      have hi : Δ ⊢[PRAAx] lt i N' := Prf.hyp0
      have hp : Δ ⊢[PRAAx] positiveRamification L' N' := by
        simpa only [Δ,L',N',Fm.shift,Syn.shift,subst_positiveRamification] using he.shift.wk.wk
      have previous : Δ ⊢[PRAAx] componentSum posit (profile L' i) ≐ ap2 (sumF f) i L' :=
        .impE Prf.hyp1 (le_trans (le_succ_self _) hi)
      have localTotal := local_component_sum posit (entry L' i) (ramification_at L' N' i hp hi)
      have step : Δ ⊢[PRAAx] ap2 (sumF f) (succ i) L' ≐
          ap2 (sumF f) i L' + fstT (sndT (entry L' i)) * localSide posit (entry L' i) := by
        simpa only [f,side_body_at,residue] using sum_succ' (Γ := Δ) f i L'
      exact (component_congr posit (profile_succ L' i)).eqTrans
        ((component_append posit _ _).eqTrans ((congrAdd previous localTotal).eqTrans step.eqSymm))
  have h : Γ ⊢[PRAAx] le N N ⟶ componentSum posit (profile L N) ≐ ap2 (sumF f) N L := by
    ipra_simpa_inst [Fm.subst_imp,Fm.subst_eq,subst_le,subst_componentSum,subst_profile,subst_ap2] using all.allE N
  exact .impE h (le_refl N)

/-- The same generated list gives the correct signed sum at its actual
computed degree. Both components are exact, before cancellation. -/
theorem profile_exponent_sum (L N : PTm n) (he : Γ ⊢[PRAAx] positiveRamification L N) :
    Γ ⊢[PRAAx] ZT.eq (exponent L N) (exponentSum (profile L N) (degree L N)) := by
  let E := profile L N
  have len := profile_length (Γ := Γ) L N
  have p : Γ ⊢[PRAAx] (exponentSum E (degree L N)).pos ≐ (exponent L N).pos := by
    exact (congrAp2 (sumF (componentBody true)) len.eqSymm (.eqRefl E)).eqTrans
      (component_profile_sum true L N he)
  have q : Γ ⊢[PRAAx] (exponentSum E (degree L N)).neg ≐ (exponent L N).neg := by
    exact (congrAp2 (sumF (componentBody false)) len.eqSymm (.eqRefl E)).eqTrans
      (component_profile_sum false L N he)
  exact congrAdd p.eqSymm q

theorem profile_exponent_sum_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 2
    (positiveRamification (var 0) (var 1) ⟶
      ZT.eq (exponent (var 0) (var 1)) (exponentSum (profile (var 0) (var 1)) (degree (var 0) (var 1)))) :=
  closeUniv 2 (.impI (profile_exponent_sum _ _ Prf.hyp0))

/-- This receiver computes the degree and the signed diagonal profile
from the same local rows that supply the place inequalities. -/
theorem norm_budget_of_balanced_profile (F G A A' C C' p L N D : PTm n) (B : ZT n)
    (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] unitCertificate p A A' (degree L N)) (hc : Γ ⊢[PRAAx] unitCertificate p C C' (degree L N))
    (hd : Γ ⊢[PRAAx] profileCheck (multiplicationMatrix F G (degree L N)) A C p (profile L N) (degree L N) ≐ one)
    (he : Γ ⊢[PRAAx] positiveRamification L N) (hs : Γ ⊢[PRAAx] localBound L N D B) :
    Γ ⊢[PRAAx] zle (- (ZT.ofNat D * value p (norm F G (degree L N)))) (B * ZT.ofNat (degree L N)) :=
  norm_place_budget F G A A' C C' p (profile L N) L N D (degree L N) B hp ha hc hd
    (.eqRefl _) (profile_exponent_sum L N he) hs

theorem norm_budget_of_balanced_profile_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 12
    (prime (var 6) ⟶ unitCertificate (var 6) (var 2) (var 3) (degree (var 7) (var 8)) ⟶
      unitCertificate (var 6) (var 4) (var 5) (degree (var 7) (var 8)) ⟶
      profileCheck (multiplicationMatrix (var 0) (var 1) (degree (var 7) (var 8))) (var 2) (var 4)
        (var 6) (profile (var 7) (var 8)) (degree (var 7) (var 8)) ≐ one ⟶
      positiveRamification (var 7) (var 8) ⟶
      localBound (var 7) (var 8) (var 9) (⟨var 10,var 11⟩ : ZT 12) ⟶
      zle (- (ZT.ofNat (var 9) * value (var 6) (norm (var 0) (var 1) (degree (var 7) (var 8)))))
        ((⟨var 10,var 11⟩ : ZT 12) * ZT.ofNat (degree (var 7) (var 8)))) :=
  closeUniv 12 (.impI (.impI (.impI (.impI (.impI (.impI
    (norm_budget_of_balanced_profile _ _ _ _ _ _ _ _ _ _ _ Prf.hyp1.wk.wk.wk.wk
      Prf.hyp1.wk.wk.wk Prf.hyp1.wk.wk Prf.hyp1.wk Prf.hyp1 Prf.hyp0)))))))

end LeanProofs.IPRA.Analysis.RationalMonicBalancedPlaceProfile
