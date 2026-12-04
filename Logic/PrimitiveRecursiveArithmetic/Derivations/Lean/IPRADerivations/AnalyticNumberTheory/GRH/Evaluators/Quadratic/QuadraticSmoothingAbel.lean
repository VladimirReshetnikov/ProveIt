import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quadratic.QuadraticSmoothingMonotone
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RealCharPeriod
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Bounds.AbelBound

/-!
# The Abel budget for quadratic smoothing

The error weight is antitone through the requested cutoff and is zero beyond it.
The positive-index real character prefixes have budget equal to the number of
negative residues in one period. Abel summation controls the weighted error
by this count times the first error weight.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra exports
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_up_shift')
open LeanProofs.IPRA.AnalyticNumberTheory.Totatives (sg_lt sg_le)
open LeanProofs.IPRA.Signum (sg)

variable {k : Nat} {Γ : List (Fm PTm k)}

/-- The common parameter for the smoothing weights and the character. -/
abbrev smoothingParam (X Y z : PTm k) := pairT X (pairT Y z)

/-- Read the periodic row at `i+1` to index positive arguments from zero. -/
def smoothingCharacterIndex (χ : PTm 2) : PTm 2 :=
  Syn.subst ![var 0, sndT (sndT (var 1))] (shiftBody (perB χ))

theorem smoothing_character_index_at (χ : PTm 2) (i X Y z : PTm k) :
    Γ ⊢[PRAAx] inst2 (smoothingCharacterIndex χ) i (smoothingParam X Y z) ≐ inst2 (perB χ) (succ i) z := by
  simp only [smoothingCharacterIndex, inst2, subst_reindex2, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, subst_sndT]
  exact (congrInst2 (shiftBody (perB χ)) (.eqRefl _) (Prf.sndE (snd_pair _ _))).eqTrans
    (by rw [inst2_shiftBody]; exact .eqRefl _)

theorem smoothing_character_prefix_at (χ : PTm 2) (I X Y z : PTm k) :
    Γ ⊢[PRAAx] ap2 (sumF (smoothingCharacterIndex χ)) I (smoothingParam X Y z) ≐
      ap2 (sumF (shiftBody (perB χ))) I z := by
  refine sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  simp only [smoothingParam, shift_pairT, inst2_shiftBody]
  exact smoothing_character_index_at χ _ _ _ _

/-- The nonnegative factorial-cleared error at `i+1`, set to zero for `i≥Y`. -/
def smoothingErrorWeight : PTm 2 :=
  let z := var 1
  let i := var 0
  sg (monus (fstT (sndT z)) i) *
    quadraticSmoothingError (succ i) (fstT z) (fstT (sndT z)) (sndT (sndT z))

private theorem subst_smoothing_error {m : Nat} (σ : Fin k → PTm m) (d X Y z : PTm k) :
    Syn.subst σ (quadraticSmoothingError d X Y z) =
      quadraticSmoothingError (Syn.subst σ d) (Syn.subst σ X) (Syn.subst σ Y) (Syn.subst σ z) := by
  simp [quadraticSmoothingError, quadraticSmoothingRemainder, quadraticSmoothingKernel, fact]

private theorem smoothing_error_congr {d X X' Y Y' z z' : PTm k}
    (hX : Γ ⊢[PRAAx] X ≐ X') (hY : Γ ⊢[PRAAx] Y ≐ Y') (hz : Γ ⊢[PRAAx] z ≐ z') :
    Γ ⊢[PRAAx] quadraticSmoothingError d X Y z ≐ quadraticSmoothingError d X' Y' z' := by
  let b : PTm 4 := quadraticSmoothingError (var 0) (var 1) (var 2) (var 3)
  have h := Prf.eqCongr (Γ := Γ) b (σ := ![d, X, Y, z]) (σ' := ![d, X', Y', z'])
    (fun j => by
      fin_cases j
      · exact (Prf.eqRefl d : Γ ⊢[PRAAx] d ≐ d)
      · exact hX
      · exact hY
      · exact hz)
  simpa [b, subst_smoothing_error] using h

theorem smoothing_error_weight_at (i X Y z : PTm k) :
    Γ ⊢[PRAAx] inst2 smoothingErrorWeight i (smoothingParam X Y z) ≐
      sg (monus Y i) * quadraticSmoothingError (succ i) X Y z := by
  simp only [inst2, smoothingErrorWeight, Signum.sg, PTm.subst_mul, PTm.subst_monus, subst_smoothing_error,
    subst_fstT, subst_sndT, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hX := fst_pair (Γ := Γ) X (pairT Y z)
  have hY := Prf.fstE (snd_pair (Γ := Γ) X (pairT Y z))
  have hz := Prf.sndE (snd_pair (Γ := Γ) X (pairT Y z))
  exact congrMul (Common.congrSg (congrMonus hY (.eqRefl _))) (smoothing_error_congr hX hY hz)

private theorem smoothing_error_active {i Y : PTm k} (X z : PTm k) (hi : Γ ⊢[PRAAx] lt i Y) :
    Γ ⊢[PRAAx] inst2 smoothingErrorWeight i (smoothingParam X Y z) ≐
      quadraticSmoothingError (succ i) X Y z :=
  (smoothing_error_weight_at i X Y z).eqTrans ((congrMul (sg_lt hi) (.eqRefl _)).eqTrans (one_mul _))

private theorem smoothing_error_cutoff {i Y : PTm k} (X z : PTm k) (hi : Γ ⊢[PRAAx] le Y i) :
    Γ ⊢[PRAAx] inst2 smoothingErrorWeight i (smoothingParam X Y z) ≐ zero :=
  (smoothing_error_weight_at i X Y z).eqTrans (mul_eq_zero_of_left (sg_le hi))

private theorem smoothing_error_weight_step {i X Y : PTm k} (z : PTm k)
    (hX : Γ ⊢[PRAAx] le one X) (hi : Γ ⊢[PRAAx] lt i Y) :
    Γ ⊢[PRAAx] le (inst2 smoothingErrorWeight (succ i) (smoothingParam X Y z))
      (inst2 smoothingErrorWeight i (smoothingParam X Y z)) := by
  refine .orE (lt_or_le (succ i) Y) ?_ ?_
  · refine le_congr (smoothing_error_active X z Prf.hyp0).eqSymm
      (smoothing_error_active X z hi.wk).eqSymm ?_
    exact quadratic_smoothing_error_antitone hX.wk (Common.one_le_succ i) (le_succ_self _) Prf.hyp0 z
  · exact le_congr (smoothing_error_cutoff X z Prf.hyp0).eqSymm (.eqRefl _) (zero_le _)

/-- When twice the period count is at most the modulus, its successor is at most the modulus. -/
theorem smoothing_count_cutoff {B q : PTm k} (hq : Γ ⊢[PRAAx] le two q) (hB : Γ ⊢[PRAAx] le (two * B) q) :
    Γ ⊢[PRAAx] le (succ B) q := by
  refine .orE (zero_or_succ B) ?_ ?_
  · exact le_congr (congrSucc Prf.hyp0).eqSymm (.eqRefl _) (le_trans Common.one_le_two hq.wk)
  · exact le_trans (le_congr (succ_eq_add_one _).eqSymm (by ipra_ring)
      (add_le_add_left B (Common.one_le_of_pos Prf.hyp0))) hB.wk

/-- Abel's inequality for the exact factorial-cleared smoothing error of a real character. -/
theorem real_char_smoothing_error_budget (χp χm : PTm 2) {q t X Y : PTm k}
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (hb : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶
      le (inst2 χp (var 0) (Syn.shift t) + inst2 χm (var 0) (Syn.shift t)) one))
    (hc : Γ ⊢[PRAAx] ap2 (sumF χp) q t ≐ ap2 (sumF χm) q t)
    (h0 : Γ ⊢[PRAAx] inst2 (perB χp) zero (pairT q t) ≐ inst2 (perB χm) zero (pairT q t))
    (hX : Γ ⊢[PRAAx] le one X) (hY : Γ ⊢[PRAAx] le one Y) :
    let B := ap2 (sumF χm) q t
    let z := smoothingParam X Y (pairT q t)
    Γ ⊢[PRAAx] le
      (absd (ap2 (sumF (AbelParts.agB (smoothingCharacterIndex χp) smoothingErrorWeight)) Y z)
        (ap2 (sumF (AbelParts.agB (smoothingCharacterIndex χm) smoothingErrorWeight)) Y z))
      (num 3 * B * fact Y * (X * X)) := by
  let B := ap2 (sumF χm) q t
  let z := smoothingParam X Y (pairT q t)
  let ap := smoothingCharacterIndex χp
  let am := smoothingCharacterIndex χm
  let g := smoothingErrorWeight
  have hY' := Common.pos_of_one_le hY
  let C := lt (var 0) (Syn.shift (succ (pred Y))) :: Γ.map Fm.shift
  have bound := abel_bound (Γ := Γ) ap am g (pred Y) z B (.allI (.impI (by
    simp only [z, smoothingParam, shift_pairT]
    have hi : C ⊢[PRAAx] lt (var 0) (Syn.shift Y) :=
      lt_congr (.eqRefl _) (Order.shift_eq hY').wk.eqSymm Prf.hyp0
    exact smoothing_error_weight_step _ (Order.shift_one_le hX).wk hi))) (.allI (.impI (by
    simp only [ap, am, z, smoothingParam, shift_pairT]
    have hb' : Γ.map Fm.shift ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (Syn.shift q)) ⟶
        le (inst2 χp (var 0) (Syn.shift (Syn.shift t)) + inst2 χm (var 0) (Syn.shift (Syn.shift t))) one) := by
      have h := hb.shift
      simp only [Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt, subst_le, subst_inst2, PTm.subst_add,
        subst_up_shift', Syn.subst_var, Syn.up_zero, ConciseIPRA.PTm.subst_succ,
        ConciseIPRA.PTm.subst_zero] at h
      exact h
    have hc' : Γ.map Fm.shift ⊢[PRAAx]
        ap2 (sumF χp) (Syn.shift q) (Syn.shift t) ≐ ap2 (sumF χm) (Syn.shift q) (Syn.shift t) := by
      simpa [Syn.shift] using Order.shift_eq hc
    have hz' : Γ.map Fm.shift ⊢[PRAAx] inst2 (perB χp) zero (pairT (Syn.shift q) (Syn.shift t)) ≐
        inst2 (perB χm) zero (pairT (Syn.shift q) (Syn.shift t)) := by
      simpa [Syn.shift] using Order.shift_eq h0
    have h := (real_char_shifted_prefix_budget (Γ := C) χp χm (Common.pos_shift hq).wk hb'.wk hc'.wk hz'.wk
      (succ (var 0))).andE₁
    have atPrefix (χ : PTm 2) := smoothing_character_prefix_at (Γ := C) χ (succ (var 0))
      (Syn.shift X) (Syn.shift Y) (pairT (Syn.shift q) (Syn.shift t))
    have h' := le_congr (cps_absd_congr (atPrefix χp).eqSymm (atPrefix χm).eqSymm) (.eqRefl _) h
    simpa [B, C, smoothingParam, Syn.shift] using h')))
  have hs : Γ ⊢[PRAAx] inst2 g zero z ≐ quadraticSmoothingError one X Y (pairT q t) :=
    smoothing_error_active X _ hY
  have err := (quadratic_smoothing_error_bounds (X := X) Common.one_pos hY (pairT q t)).andE₂
  have hL := cps_absd_congr (congrAp2 (sumF (AbelParts.agB ap g)) hY'.eqSymm (.eqRefl z))
    (congrAp2 (sumF (AbelParts.agB am g)) hY'.eqSymm (.eqRefl z))
  have hR := mul_le_mul_left B (le_congr hs.eqSymm (.eqRefl _) err)
  exact le_trans (le_congr hL (.eqRefl _) bound) (le_congr (.eqRefl _) (by ipra_ring) hR)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
