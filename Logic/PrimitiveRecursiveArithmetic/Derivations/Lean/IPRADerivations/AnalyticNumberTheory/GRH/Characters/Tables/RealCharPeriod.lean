import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RealCharDivisor
import IPRADerivations.AnalyticNumberTheory.Riemann.PrimeCriteria.PowerResidue
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.Totatives

/-!
# Cancellation and half-modulus prefix bounds for a real character

Multiplication by a unit with character value `−1` permutes the residues and
negates the signed row. The equal period counts, together with the bit bound,
bound every incomplete period by half the modulus.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_up_shift')
open LeanProofs.IPRA.AnalyticNumberTheory.Euler (lift3 s3 t3 at_pair inst3_s inst3_t)
open LeanProofs.IPRA.AnalyticNumberTheory.PowerResidue (inv inv_spec)
open LeanProofs.IPRA.AnalyticNumberTheory.Totatives (sum_perm)

variable {k : Nat} {Γ : List (Fm PTm k)}

local notation "𝔞" a:max => Groth.ι (Q.mk _ a)

private def inversePart : PTm 2 := inv (var 0) (var 1)
private def unitMap : PTm 2 := LeanProofs.IPRA.fstB (lift3 s3)
private def unitInverseMap : PTm 2 := LeanProofs.IPRA.fstB (lift3 (t3 inversePart))

private theorem inst_inverse_part (a q : PTm k) : inst2 inversePart a q = inv a q := by
  have h : (fun i : Fin 2 => Syn.subst ![a, q] (![var 0, var 1] i)) = ![a, q] := by
    funext i
    fin_cases i <;> rfl
  simp [inst2, inversePart, inv, PowerResidue.bC, PowerResidue.bS, PowerResidue.bT, Bezout.cur, h]

private theorem read_parameter (f : PTm 2) (i x t : PTm k) :
    Γ ⊢[PRAAx] inst2 (LeanProofs.IPRA.sndB f) i (pairT x t) ≐ inst2 f i t := by
  rw [LeanProofs.IPRA.inst2_sndB]
  exact congrInst2 f (.eqRefl _) (snd_pair _ _)

private theorem unit_map_at (i u q t : PTm k) :
    Γ ⊢[PRAAx] inst2 unitMap i (pairT (pairT u q) t) ≐ rem (u * i) q := by
  simp only [unitMap, LeanProofs.IPRA.inst2_fstB]
  exact (congrInst2 (lift3 s3) (.eqRefl _) (fst_pair _ _)).eqTrans
    ((at_pair s3 i u q).eqTrans (by rw [inst3_s]; exact .eqRefl _))

private theorem unit_inverse_map_at (i u q t : PTm k) :
    Γ ⊢[PRAAx] inst2 unitInverseMap i (pairT (pairT u q) t) ≐ rem (inst2 inversePart u q * i) q := by
  simp only [unitInverseMap, LeanProofs.IPRA.inst2_fstB]
  exact (congrInst2 (lift3 (t3 inversePart)) (.eqRefl _) (fst_pair _ _)).eqTrans
    ((at_pair (t3 inversePart) i u q).eqTrans (by rw [inst3_t]; exact .eqRefl _))

private theorem unit_perm_sum (f : PTm 2) {u q : PTm k} (t : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hu : Γ ⊢[PRAAx] gcd u q ≐ one) :
    let y := pairT (pairT u q) t
    Γ ⊢[PRAAx] ap2 (sumF (Permutation.FS (LeanProofs.IPRA.sndB f) unitMap)) q y ≐ ap2 (sumF f) q t := by
  let y := pairT (pairT u q) t
  have hq' := Euler.shift_le_two hq
  have hinv : Γ.map Fm.shift ⊢[PRAAx]
      rem (Syn.shift u * inst2 inversePart (Syn.shift u) (Syn.shift q)) (Syn.shift q) ≐ rem one (Syn.shift q) := by
    rw [inst_inverse_part]
    exact inv_spec hq' (Euler.shift_cop hu)
  have hr : Γ ⊢[PRAAx] Permutation.rangeAll unitMap q y := by
    refine .allI ?_
    simp only [y, shift_pairT]
    exact lt_congr (unit_map_at _ _ _ _).eqSymm (.eqRefl _) (Euler.rem_lt hq' _)
  have hi : Γ ⊢[PRAAx] Permutation.invAll unitMap unitInverseMap q y := by
    refine .allI (.impI (.andI ?_ ?_))
    · simp only [y, shift_pairT]
      exact lt_congr (unit_inverse_map_at _ _ _ _).eqSymm (.eqRefl _) (Euler.rem_lt hq'.wk _)
    · simp only [y, shift_pairT]
      exact (unit_map_at _ _ _ _).eqTrans ((congrAp2 remF
        (congrMul (.eqRefl _) (unit_inverse_map_at _ _ _ _)) (.eqRefl _)).eqTrans
          (Euler.sigma_tau hq'.wk hinv.wk Prf.hyp0))
  have hh : Γ ⊢[PRAAx] Permutation.retAll unitMap unitInverseMap q y := by
    refine .allI (.impI ?_)
    simp only [y, shift_pairT]
    exact (unit_inverse_map_at _ _ _ _).eqTrans ((congrAp2 remF
      (congrMul (.eqRefl _) (unit_map_at _ _ _ _)) (.eqRefl _)).eqTrans
        (Euler.tau_sigma hq'.wk hinv.wk Prf.hyp0))
  refine (sum_perm (f := LeanProofs.IPRA.sndB f) hr hi hh).eqTrans
    (sum_congr_bounded _ _ _ _ q (.allI (.impI ?_)))
  simp only [y, shift_pairT]
  exact read_parameter f _ _ _

private theorem cancel_subst_val {m : Nat} (σ : Fin k → PTm m) (f : ZB) (i z : PTm k) :
    (f.val i z).subst σ = f.val (Syn.subst σ i) (Syn.subst σ z) := by
  simp only [ZB.val, ZT.subst, subst_inst2]

private theorem cancel_subst_mul {m : Nat} (σ : Fin k → PTm m) (χp χm : PTm 2) (q t : PTm k) :
    (realPeriodicMul χp χm q t).subst σ = realPeriodicMul χp χm (Syn.subst σ q) (Syn.subst σ t) := by
  simp only [realPeriodicMul, Fm.subst_all, ZT.subst_eq, ZT.subst_mul, cancel_subst_val, PTm.subst_mul,
    subst_up_shift', subst_pairT, Syn.subst_var, Syn.up_one, Syn.up_zero, Syn.shift_var]
  rfl

private theorem periodic_residue_toZ (χp χm : PTm 2) (i q t : PTm k) :
    ZT.toZ Γ ((realPeriodicBody χp χm).val i (pairT q t)) =
      𝔞 (inst2 χp (rem i q) t) - 𝔞 (inst2 χm (rem i q) t) := by
  simp only [ZB.toZ_val, realPeriodicBody, natEq (perB_at (Γ := Γ) _ i q t)]

/-- A negative unit forces cancellation of the real character over a full period. -/
theorem real_char_period_cancel (χp χm : PTm 2) {u q t : PTm k}
    (hq : Γ ⊢[PRAAx] le two q) (hu : Γ ⊢[PRAAx] gcd u q ≐ one)
    (huq : Γ ⊢[PRAAx] lt u q)
    (hmul : Γ ⊢[PRAAx] realPeriodicMul χp χm q t)
    (hP : Γ ⊢[PRAAx] inst2 χp u t ≐ zero)
    (hM : Γ ⊢[PRAAx] inst2 χm u t ≐ one) :
    Γ ⊢[PRAAx] ap2 (sumF χp) q t ≐ ap2 (sumF χm) q t := by
  let y := pairT (pairT u q) t
  let f : ZB := ⟨LeanProofs.IPRA.sndB χp, LeanProofs.IPRA.sndB χm⟩
  let g : ZB := ⟨Permutation.FS f.pos unitMap, Permutation.FS f.neg unitMap⟩
  have eq := ZB.toZ_sum_congr (Γ := Γ) g (-f) y y q (.allI (.impI (by
    simp only [y, shift_pairT]
    let C := lt (var 0) (Syn.shift q) :: Γ.map Fm.shift
    let u' := Syn.shift u
    let q' := Syn.shift q
    let t' := Syn.shift t
    let y' := pairT (pairT u' q') t'
    let i : PTm (k + 1) := var 0
    have hq' := Euler.shift_le_two hq
    have hmul' : Γ.map Fm.shift ⊢[PRAAx] realPeriodicMul χp χm q' t' := by
      simpa only [q', t', Fm.shift, Syn.shift, cancel_subst_mul] using hmul.shift
    have hu' : C ⊢[PRAAx] rem u' q' ≐ u' := Euler.rem_small hq'.wk (Order.shift_lt huq).wk
    have hi' : C ⊢[PRAAx] rem i q' ≐ i := Euler.rem_small hq'.wk Prf.hyp0
    have h0 : C ⊢[PRAAx] inst2 χp u' t' ≐ zero := by
      simpa [C, i, q', u', t', Syn.shift] using (Order.shift_eq hP).wk (ψ := lt i q')
    have h1 : C ⊢[PRAAx] inst2 χm u' t' ≐ one := by
      simpa [C, i, q', u', t', Syn.shift] using (Order.shift_eq hM).wk (ψ := lt i q')
    have a (w : PTm 2) : C ⊢[PRAAx] inst2 (Permutation.FS (LeanProofs.IPRA.sndB w) unitMap) i y' ≐
        inst2 w (rem (u' * i) q') t' := by
      rw [Permutation.inst2_FS]
      exact (read_parameter w _ _ _).eqTrans (congrInst2 w (unit_map_at _ _ _ _) (.eqRefl _))
    have hm := ZT.toZ_eq (real_periodic_mul_at (Γ := C) χp χm hmul'.wk u' i)
    simp only [ZT.toZ_mul, periodic_residue_toZ, natEq (congrInst2 χp hu' (.eqRefl t')),
      natEq (congrInst2 χm hu' (.eqRefl t')), natEq (congrInst2 χp hi' (.eqRefl t')),
      natEq (congrInst2 χm hi' (.eqRefl t')), natEq h0, natEq h1, Q.mk_zero, Q.mk_one, map_zero,
      map_one] at hm
    apply ZT.derive
    change ZT.toZ C (g.val i y') = ZT.toZ C ((⟨f.neg, f.pos⟩ : ZB).val i y')
    simp only [g, f, ZB.toZ_val, natEq (a χp), natEq (a χm)]
    rw [natEq (read_parameter (Γ := C) χp i (pairT u' q') t'),
      natEq (read_parameter (Γ := C) χm i (pairT u' q') t')]
    linear_combination hm)))
  have hp := natEq (unit_perm_sum (Γ := Γ) χp t hq hu)
  have hm := natEq (unit_perm_sum (Γ := Γ) χm t hq hu)
  have hp' : Γ ⊢[PRAAx] ap2 (sumF f.pos) q y ≐ ap2 (sumF χp) q t := by
    refine sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    simp only [y, shift_pairT]
    exact read_parameter χp _ _ _
  have hm' : Γ ⊢[PRAAx] ap2 (sumF f.neg) q y ≐ ap2 (sumF χm) q t := by
    refine sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    simp only [y, shift_pairT]
    exact read_parameter χm _ _ _
  rw [ZB.toZ_sum_neg, ZB.toZ_sum, ZB.toZ_sum] at eq
  refine Common.two_mul_cancel ?_
  ipra_lc [g, f, y] eq - hp + hm - natEq hp' + natEq hm'


/-- The zero argument has matching positive and negative bits when a negative unit exists. -/
theorem real_char_zero_cancel (χp χm : PTm 2) {u q t : PTm k}
    (hq : Γ ⊢[PRAAx] le two q) (huq : Γ ⊢[PRAAx] lt u q)
    (hmul : Γ ⊢[PRAAx] realPeriodicMul χp χm q t)
    (hP : Γ ⊢[PRAAx] inst2 χp u t ≐ zero)
    (hM : Γ ⊢[PRAAx] inst2 χm u t ≐ one) :
    Γ ⊢[PRAAx] inst2 (perB χp) zero (pairT q t) ≐ inst2 (perB χm) zero (pairT q t) := by
  have h := ZT.toZ_eq (real_periodic_mul_at χp χm hmul u zero)
  have hu := Euler.rem_small hq huq
  have ru (f : PTm 2) := natEq ((perB_at (Γ := Γ) f u q t).eqTrans (congrInst2 f hu (.eqRefl _)))
  have r0 (f : PTm 2) := natEq (congrInst2 (perB f) (mul_zero (Γ := Γ) u) (.eqRefl (pairT q t)))
  simp only [ZT.toZ_mul, ZB.toZ_val, realPeriodicBody, r0, ru, natEq hP, natEq hM,
    Q.mk_zero, Q.mk_one, map_zero, map_one] at h
  refine Common.two_mul_cancel ?_
  ipra_lc h

private theorem residue_prefix_le (f : PTm 2) {r q : PTm k} (t : PTm k) (hr : Γ ⊢[PRAAx] le r q) :
    Γ ⊢[PRAAx] le (ap2 (sumF f) r t) (ap2 (sumF f) q t) :=
  le_of_eq_add ((congrAp2 (sumF f) (eq_add_of_le hr) (.eqRefl _)).eqTrans (sum_split f _ _ _))

/-- The common period count bounds every signed prefix and is at most half the modulus. -/
theorem real_char_prefix_budget (χp χm : PTm 2) {q t : PTm k}
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (hb : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶
      le (inst2 χp (var 0) (Syn.shift t) + inst2 χm (var 0) (Syn.shift t)) one))
    (hc : Γ ⊢[PRAAx] ap2 (sumF χp) q t ≐ ap2 (sumF χm) q t) (x : PTm k) :
    let B := ap2 (sumF χm) q t
    Γ ⊢[PRAAx] le (absd (ap2 (sumF (perB χp)) x (pairT q t)) (ap2 (sumF (perB χm)) x (pairT q t))) B ⋏
      le (two * B) q := by
  let r := rem x q
  let m := quo x q
  let B := ap2 (sumF χm) q t
  let P := ap2 (sumF χp) r t
  let M := ap2 (sumF χm) r t
  have hr := le_of_lt (Multiplicative.rem_lt' hq x)
  have ep (f : PTm 2) := (cps_split f hq x t).eqTrans
    (congrAdd (.eqRefl (m * ap2 (sumF f) q t)) (per_aligned_sum f m t hq (.eqRefl _) hr))
  have eP := (ep χp).eqTrans ((congrAdd (congrMul (.eqRefl _) hc) (.eqRefl _)).eqTrans (add_comm _ _))
  have eM := (ep χm).eqTrans (add_comm _ _)
  have hP : Γ ⊢[PRAAx] le P B := le_congr (.eqRefl _) hc (residue_prefix_le χp t hr)
  have hM : Γ ⊢[PRAAx] le M B := residue_prefix_le χm t hr
  have hpart := absd_le (le_trans hP (le_add_left B M)) (le_trans hM (le_add_left B P))
  refine .andI (cps_absd_cancel eP eM hpart) ?_
  have hsum := sum_le_uniform_bound (Γ := Γ) (addBody χp χm) (N := q) (L := one) (x := t) (by
    simpa [Syn.shift, inst2_addBody] using hb)
  have heq : Γ ⊢[PRAAx] ap2 (sumF (addBody χp χm)) q t ≐ two * B :=
    (sum_add χp χm q t).eqTrans ((congrAdd hc (.eqRefl _)).eqTrans (by dsimp only [B]; ipra_ring))
  exact le_congr heq (Common.mul_one_right _) hsum

/-- The same budget for a prefix starting at the first positive argument. -/
theorem real_char_shifted_prefix_budget (χp χm : PTm 2) {q t : PTm k}
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (hb : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶
      le (inst2 χp (var 0) (Syn.shift t) + inst2 χm (var 0) (Syn.shift t)) one))
    (hc : Γ ⊢[PRAAx] ap2 (sumF χp) q t ≐ ap2 (sumF χm) q t)
    (h0 : Γ ⊢[PRAAx] inst2 (perB χp) zero (pairT q t) ≐ inst2 (perB χm) zero (pairT q t))
    (x : PTm k) :
    let B := ap2 (sumF χm) q t
    Γ ⊢[PRAAx] le
      (absd (ap2 (sumF (shiftBody (perB χp))) x (pairT q t))
        (ap2 (sumF (shiftBody (perB χm))) x (pairT q t))) B ⋏
      le (two * B) q := by
  have hp := real_char_prefix_budget χp χm hq hb hc (succ x)
  have p := (sum_shift (perB χp) x (pairT q t)).eqTrans ((congrAdd h0 (.eqRefl _)).eqTrans (add_comm _ _))
  have m := (sum_shift (Γ := Γ) (perB χm) x (pairT q t)).eqTrans (add_comm _ _)
  refine .andI ?_ hp.andE₂
  exact le_congr ((cps_absd_congr p m).eqTrans (AbsDiff.absd_shift_eq _ _ _)) (.eqRefl _) hp.andE₁

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
