import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Arithmetic.CharPartialSums
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RealCharClosure
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Convolution.ConvolutionSignedAlgebra
import IPRADerivations.Core.IntOrder
import IPRADerivations.Core.ParityArith

/-!
# The divisor row of a real character

The signed periodic reading of a real character is completely multiplicative. Consequently its
Dirichlet convolution with the constant-one row is multiplicative. This supplies the divisor row
for the finite quadratic-smoothing argument at one in the GRH iPRA translation. The local geometric
sum of character values on powers is nonnegative at every exponent, and at least one at each even
exponent.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_up_shift')

variable {k : Nat} {Γ : List (Fm PTm k)}

/-- The signed character at all natural arguments, with parameter `⟨q,t⟩`. -/
def realPeriodicBody (χp χm : PTm 2) : ZB := ⟨perB χp, perB χm⟩

/-- The completely multiplicative law of the periodic row, with no coprimality restriction. -/
def realPeriodicMul (χp χm : PTm 2) (q t : PTm k) : Fm PTm k :=
  let χ := realPeriodicBody χp χm
  let z := Syn.shift (Syn.shift (pairT q t))
  Fm.all (Fm.all (ZT.eq (χ.val (var 1 * var 0) z) (χ.val (var 1) z * χ.val (var 0) z)))

private theorem periodic_part_mul_at (w a b a' b' : PTm 2) {q t x y : PTm k}
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (h : Γ ⊢[PRAAx] lt (rem x q) q ⟶ (lt (rem y q) q ⟶
      (inst2 w (rem (rem x q * rem y q) q) t ≐
        inst2 a (rem x q) t * inst2 b (rem y q) t + inst2 a' (rem x q) t * inst2 b' (rem y q) t))) :
    Γ ⊢[PRAAx] inst2 (perB w) (x * y) (pairT q t) ≐
      inst2 (perB a) x (pairT q t) * inst2 (perB b) y (pairT q t) +
        inst2 (perB a') x (pairT q t) * inst2 (perB b') y (pairT q t) := by
  have atResidues := Prf.impE (Prf.impE h (Multiplicative.rem_lt' hq x)) (Multiplicative.rem_lt' hq y)
  exact (perB_at w (x * y) q t).eqTrans
    ((congrInst2 w (rem_mul_rems x y hq) (.eqRefl t)).eqTrans
      (atResidues.eqTrans
        (congrAdd (congrMul (perB_at a x q t) (perB_at b y q t))
          (congrMul (perB_at a' x q t) (perB_at b' y q t))).eqSymm))

/-- Residue multiplicativity gives complete multiplicativity of the periodic character. -/
theorem real_periodic_mul (χp χm : PTm 2) {q t : PTm k}
    (hq : Γ ⊢[PRAAx] le one q)
    (hp : Γ ⊢[PRAAx] realCharMulP χp χm q t)
    (hm : Γ ⊢[PRAAx] realCharMulM χp χm q t) :
    Γ ⊢[PRAAx] realPeriodicMul χp χm q t := by
  let q' := Syn.shift (Syn.shift q)
  let t' := Syn.shift (Syn.shift t)
  let x : PTm (k + 2) := var 1
  let y : PTm (k + 2) := var 0
  have hq' := Common.pos_of_one_le (Order.shift_one_le (Order.shift_one_le hq))
  have hP := rcc_mul_hyp_at χp χp χp χm χm hp (rem x q') (rem y q')
  have hM := rcc_mul_hyp_at χm χp χm χm χp hm (rem x q') (rem y q')
  unfold realPeriodicMul
  refine .allI (.allI ?_)
  simp only [shift_pairT]
  exact congrAdd
    (periodic_part_mul_at (t := t') χp χp χp χm χm hq' hP)
    (periodic_part_mul_at (t := t') χm χp χm χm χp hq' hM).eqSymm

/-- The positive and negative parts of a periodic character sum to at most one at every argument. -/
theorem real_periodic_bound_at (χp χm : PTm 2) {q t : PTm k}
    (hq : Γ ⊢[PRAAx] le one q)
    (hb : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶
      le (inst2 χp (var 0) (Syn.shift t) + inst2 χm (var 0) (Syn.shift t)) one))
    (p : PTm k) :
    let x := (realPeriodicBody χp χm).val p (pairT q t)
    Γ ⊢[PRAAx] le (x.pos + x.neg) one := by
  have atResidue := Prf.allE (rem p q) hb
  simp only [Fm.subst_imp, subst_lt, subst_le, subst_inst2, PTm.subst_add,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.inst_zero,
    Syn.subst_var, Syn.subst_inst_shift] at atResidue
  exact le_congr (congrAdd (perB_at χp p q t) (perB_at χm p q t)).eqSymm (.eqRefl _)
    (Prf.impE atResidue (Multiplicative.rem_lt' (Common.pos_of_one_le hq) p))

private theorem rc_subst_val {m : Nat} (σ : Fin k → PTm m) (f : ZB) (i z : PTm k) :
    (f.val i z).subst σ = f.val (Syn.subst σ i) (Syn.subst σ z) := by
  simp only [ZB.val, ZT.subst, subst_inst2]

private theorem rc_subst_mul {m : Nat} (σ : Fin k → PTm m) (χp χm : PTm 2) (q t : PTm k) :
    (realPeriodicMul χp χm q t).subst σ = realPeriodicMul χp χm (Syn.subst σ q) (Syn.subst σ t) := by
  simp only [realPeriodicMul, Fm.subst_all, ZT.subst_eq, ZT.subst_mul, rc_subst_val, PTm.subst_mul,
    subst_up_shift', subst_pairT, Syn.subst_var, Syn.up_one, Syn.up_zero, Syn.shift_var]
  rfl

/-- Evaluate the completely multiplicative law at two natural arguments. -/
theorem real_periodic_mul_at (χp χm : PTm 2) {q t : PTm k}
    (h : Γ ⊢[PRAAx] realPeriodicMul χp χm q t) (x y : PTm k) :
    let f := realPeriodicBody χp χm
    let z := pairT q t
    Γ ⊢[PRAAx] ZT.eq (f.val (x * y) z) (f.val x z * f.val y z) := by
  unfold realPeriodicMul at h
  have hx := Prf.allE x h
  simp only [Fm.subst_all, ZT.subst_eq, ZT.subst_mul, rc_subst_val, PTm.subst_mul, subst_up_shift',
    Syn.subst_var, Syn.up_one, Syn.up_zero, Syn.inst_zero, Syn.subst_inst_shift] at hx
  have hy := Prf.allE y hx
  simpa only [ZT.subst_eq, ZT.subst_mul, rc_subst_val, PTm.subst_mul,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using hy

/-- The periodic row, normalized to `1` at `1`, meets the convolution kernel's hypotheses. -/
theorem real_periodic_multiplicative (χp χm : PTm 2) {q t : PTm k}
    (hmul : Γ ⊢[PRAAx] realPeriodicMul χp χm q t)
    (honeP : Γ ⊢[PRAAx] inst2 χp (rem one q) t ≐ one)
    (honeM : Γ ⊢[PRAAx] inst2 χm (rem one q) t ≐ zero) :
    Γ ⊢[PRAAx] ConvolutionSignedAlgebra.multiplicative (realPeriodicBody χp χm) (pairT q t) := by
  unfold ConvolutionSignedAlgebra.multiplicative
  refine .andI ?_ (.allI (.allI (.impI (.impI (.impI ?_)))))
  · exact congrAdd ((perB_at χp one q t).eqTrans honeP) ((perB_at χm one q t).eqTrans honeM).eqSymm
  · exact hmul.allOpen.allOpen.wk.wk.wk

private theorem constant_one_multiplicative (z : PTm k) :
    Γ ⊢[PRAAx] ConvolutionSignedAlgebra.multiplicative (ZB.ofNat (one : PTm 2)) z := by
  unfold ConvolutionSignedAlgebra.multiplicative
  refine .andI ?_ (.allI (.allI (.impI (.impI (.impI ?_)))))
  · apply ZT.derive
    simp [ZB.toZ_val, ZB.ofNat, inst2, Q.mk_succ, Q.mk_zero]
  · apply ZT.derive
    simp [ZB.toZ_val, ZB.ofNat, inst2, ZT.toZ_mul, Q.mk_succ, Q.mk_zero]

/-- The signed divisor sum `n ↦ Σ_{d∣n} χ(d)`, using the library's Dirichlet convolution. -/
def realCharDivisorBody (χp χm : PTm 2) : ZB :=
  ConvolutionSignedAlgebra.productBody (realPeriodicBody χp χm) (ZB.ofNat (one : PTm 2))

theorem real_char_divisor_at (χp χm : PTm 2) (n q t : PTm k) :
    Γ ⊢[PRAAx] ZT.eq ((realCharDivisorBody χp χm).val n (pairT q t))
      (ConvolutionSigned.convolution (realPeriodicBody χp χm) (ZB.ofNat (one : PTm 2)) n (pairT q t)) :=
  ConvolutionSignedAlgebra.body_value _ _ _ _

/-- The computation `Σ_{d∣n} χ(d)` is multiplicative as an iPRA formula. -/
theorem real_char_divisor_multiplicative (χp χm : PTm 2) {q t : PTm k}
    (hq : Γ ⊢[PRAAx] le one q)
    (hp : Γ ⊢[PRAAx] realCharMulP χp χm q t)
    (hm : Γ ⊢[PRAAx] realCharMulM χp χm q t)
    (honeP : Γ ⊢[PRAAx] inst2 χp (rem one q) t ≐ one)
    (honeM : Γ ⊢[PRAAx] inst2 χm (rem one q) t ≐ zero) :
    Γ ⊢[PRAAx] ConvolutionSignedAlgebra.multiplicative (realCharDivisorBody χp χm) (pairT q t) :=
  ConvolutionSignedAlgebra.convolution_multiplicative _ _
    (real_periodic_multiplicative χp χm (real_periodic_mul χp χm hq hp hm) honeP honeM)
    (constant_one_multiplicative _)

/-! ## Character values along powers -/

/-- A body evaluated on powers of a base stored in its parameter. -/
def powerCharPart (f : PTm 2) : PTm 2 :=
  Syn.subst ![pw (fstT (var 1)) (var 0), sndT (var 1)] f

/-- The signed character values `χ(p^i)`, with parameter `⟨p, ⟨q,t⟩⟩`. -/
def realPowerBody (χp χm : PTm 2) : ZB :=
  let f := realPeriodicBody χp χm
  ⟨powerCharPart f.pos, powerCharPart f.neg⟩

private theorem power_char_part_at (f : PTm 2) (i p z : PTm k) :
    Γ ⊢[PRAAx] inst2 (powerCharPart f) i (pairT p z) ≐ inst2 f (pw p i) z := by
  simp only [inst2, powerCharPart, subst_reindex2, pw, subst_ap2, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrInst2 f (congrAp2 powF (.eqRefl i) (fst_pair p z)) (snd_pair p z)

/-- Read the power row at the exponent `i`. -/
theorem real_power_at (χp χm : PTm 2) (i p q t : PTm k) :
    Γ ⊢[PRAAx] ZT.eq ((realPowerBody χp χm).val i (pairT p (pairT q t)))
      ((realPeriodicBody χp χm).val (pw p i) (pairT q t)) :=
  congrAdd (power_char_part_at _ i p (pairT q t)) (power_char_part_at _ i p (pairT q t)).eqSymm

private theorem power_value_succ (χp χm : PTm 2) {q t : PTm k}
    (h : Γ ⊢[PRAAx] realPeriodicMul χp χm q t) (p i : PTm k) :
    let f := realPeriodicBody χp χm
    let b := realPowerBody χp χm
    let z := pairT q t
    ZT.toZ Γ (b.val (succ i) (pairT p z)) =
      ZT.toZ Γ (b.val i (pairT p z)) * ZT.toZ Γ (f.val p z) := by
  let f := realPeriodicBody χp χm
  let z := pairT q t
  have e := pw_succ (Γ := Γ) p i
  have he : Γ ⊢[PRAAx] ZT.eq (f.val (pw p (succ i)) z) (f.val (pw p i * p) z) :=
    congrAdd (congrInst2 f.pos e (.eqRefl z)) (congrInst2 f.neg e.eqSymm (.eqRefl z))
  dsimp only
  rw [ZT.toZ_eq (real_power_at χp χm (succ i) p q t), ZT.toZ_eq he,
    ZT.toZ_eq (real_periodic_mul_at χp χm h (pw p i) p), ZT.toZ_mul,
    ZT.toZ_eq (real_power_at χp χm i p q t)]

private theorem real_sign_cases {u v : PTm k} (h : Γ ⊢[PRAAx] le (u + v) one) :
    Γ ⊢[PRAAx] ((u ≐ zero) ⋏ (v ≐ zero)) ⋎
      (((u ≐ one) ⋏ (v ≐ zero)) ⋎ ((u ≐ zero) ⋏ (v ≐ one))) := by
  have hu := le_trans (le_add_right u v) h
  have hv := le_trans (le_add_left v u) h
  refine .orE (zero_or_succ u) ?_ ?_
  · refine .orE (zero_or_succ v) (.orI₁ (.andI Prf.hyp1 Prf.hyp0)) ?_
    exact .orI₂ (.orI₂ (.andI Prf.hyp1 (le_antisymm hv.wk.wk (Common.one_le_of_pos Prf.hyp0))))
  · have hu1 := le_antisymm hu.wk (Common.one_le_of_pos Prf.hyp0)
    have hv0 := le_of_add_le_add_right
      (le_congr ((congrAdd hu1 (.eqRefl v)).eqTrans (add_comm _ _)) (zero_add one).eqSymm h.wk)
    exact .orI₂ (.orI₁ (.andI hu1 (le_antisymm hv0 (zero_le _))))

/-- The integer polynomial `x + x²` of a signed bit pair is twice its positive bit. -/
private theorem real_sign_square_add (x : ZT k) (h : Γ ⊢[PRAAx] le (x.pos + x.neg) one) :
    Γ ⊢[PRAAx] ZT.eq (x + x * x) (ZT.ofNat (two * x.pos)) := by
  refine .orE (real_sign_cases h) ?_ (.orE Prf.hyp0 ?_ ?_)
  all_goals
    apply ZT.derive
    rw [ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat]
    simp only [toZ_def, Q.mk_mul, map_mul]
    rw [natEq (Prf.andE₁ Prf.hyp0), natEq (Prf.andE₂ Prf.hyp0)]
    simp only [Q.mk_zero, Q.mk_succ, map_zero, map_add, map_one]
    ring

/-- Consecutive prime-power pairs are nonnegative in either pairing, from degree `2i` or `2i+1`. -/
theorem real_power_pairs_nonneg (χp χm : PTm 2) {q t : PTm k}
    (h : Γ ⊢[PRAAx] realPeriodicMul χp χm q t) (p i : PTm k)
    (hb : let x := (realPeriodicBody χp χm).val p (pairT q t)
      Γ ⊢[PRAAx] le (x.pos + x.neg) one) :
    let b := realPowerBody χp χm
    let z := pairT p (pairT q t)
    let j := i + i
    Γ ⊢[PRAAx] zle (ZT.natLit 0) (b.val j z + b.val (succ j) z) ⋏
      zle (ZT.natLit 0) (b.val (succ j) z + b.val (succ (succ j)) z) := by
  let f := realPeriodicBody χp χm
  let v := pairT q t
  let b := realPowerBody χp χm
  let z := pairT p v
  let j := i + i
  let x := f.val p v
  let a := f.val (pw p i) v
  let D := LeanProofs.IPRA.Probability.Variance.ad a.pos a.neg *
    LeanProofs.IPRA.Probability.Variance.ad a.pos a.neg
  have e := pw_add (Γ := Γ) p i i
  have hpow : Γ ⊢[PRAAx] ZT.eq (f.val (pw p j) v) (f.val (pw p i * pw p i) v) :=
    congrAdd (congrInst2 f.pos e (.eqRefl v)) (congrInst2 f.neg e.eqSymm (.eqRefl v))
  have even : ZT.toZ Γ (b.val j z) = Groth.ι (Q.mk Γ D) :=
    (ZT.toZ_eq (real_power_at χp χm j p q t)).trans
      ((ZT.toZ_eq hpow).trans
        ((ZT.toZ_eq (real_periodic_mul_at χp χm h (pw p i) (pw p i))).trans (sq_nat a)))
  have odd := power_value_succ χp χm h p j
  have next := power_value_succ χp χm h p (succ j)
  have hbM := le_trans (le_add_left x.neg x.pos) hb
  have hgap := natEq (eq_add_of_le hbM)
  have plus : ZT.toZ Γ (ZT.natLit 1 + x) = Groth.ι (Q.mk Γ (x.pos + monus one x.neg)) := by
    rw [ZT.toZ_add, ZT.toZ_natLit, Nat.cast_one, toZ_def]
    simp only [Q.mk_add, map_add, Q.mk_succ, Q.mk_zero, map_one, _root_.zero_add] at hgap ⊢
    linear_combination hgap
  have hsq := ZT.toZ_eq (real_sign_square_add x hb)
  refine .andI ?_ ?_
  · apply zle_of_toZ (D * (x.pos + monus one x.neg))
    rw [ZT.toZ_natLit, Nat.cast_zero, _root_.zero_add, Q.mk_mul, map_mul, ← plus, ZT.toZ_add, ZT.toZ_natLit,
      Nat.cast_one, ZT.toZ_add, odd, even]
    ring
  · apply zle_of_toZ (D * (two * x.pos))
    rw [ZT.toZ_natLit, Nat.cast_zero, _root_.zero_add, Q.mk_mul, map_mul, ← ZT.toZ_ofNat (Γ := Γ) (two * x.pos), ← hsq,
      ZT.toZ_add, ZT.toZ_mul, ZT.toZ_add, next, odd, even]
    ring

/-! ## Bounds for the local geometric factor -/

private theorem rc_subst_zle {m : Nat} (σ : Fin k → PTm m) (a b : ZT k) :
    (zle a b).subst σ = zle (a.subst σ) (b.subst σ) := by
  simp only [zle, subst_le, PTm.subst_add, ZT.subst]

private theorem rc_subst_sum {m : Nat} (σ : Fin k → PTm m) (b : ZB) (N z : PTm k) :
    (b.sum N z).subst σ = b.sum (Syn.subst σ N) (Syn.subst σ z) := by
  simp only [ZB.sum, ZT.subst, subst_ap2]

private theorem rc_sum_le_congr (b : ZB) {N M z : PTm k} {L : ZT k}
    (hc : Γ ⊢[PRAAx] N ≐ M) (h : Γ ⊢[PRAAx] zle L (b.sum N z)) :
    Γ ⊢[PRAAx] zle L (b.sum M z) :=
  le_congr (congrAdd (.eqRefl _) (congrAp2 (sumF b.neg) hc (.eqRefl z)))
    (congrAdd (congrAp2 (sumF b.pos) hc (.eqRefl z)) (.eqRefl _)) h

private theorem rc_sum_add_pair (b : ZB) (N z : PTm k) {L : ZT k}
    (h : Γ ⊢[PRAAx] zle L (b.sum N z))
    (hpair : Γ ⊢[PRAAx] zle (ZT.natLit 0) (b.val N z + b.val (succ N) z)) :
    Γ ⊢[PRAAx] zle L (b.sum (succ (succ N)) z) := by
  let a := b.sum N z
  let c := b.val N z + b.val (succ N) z
  let Z : ZT k := ZT.natLit 0
  let D := monus (a.pos + L.neg) (L.pos + a.neg)
  let E := monus (c.pos + Z.neg) (Z.pos + c.neg)
  have hD := zle_toZ h
  have hE := zle_toZ hpair
  rw [ZT.toZ_natLit, Nat.cast_zero, _root_.zero_add, ZT.toZ_add] at hE
  refine zle_of_toZ (D + E) ?_
  rw [Q.mk_add, map_add, ZB.toZ_sum_succ, ZB.toZ_sum_succ]
  linear_combination hD + hE

/-- The local sum of character powers is nonnegative at length `2N`, and at least one at length
`2N + 1`. In the prime-power divisor factor the latter is the even exponent case. -/
theorem real_power_prefix_bounds (χp χm : PTm 2) {q t : PTm k}
    (hmul : Γ ⊢[PRAAx] realPeriodicMul χp χm q t)
    (honeP : Γ ⊢[PRAAx] inst2 χp (rem one q) t ≐ one)
    (honeM : Γ ⊢[PRAAx] inst2 χm (rem one q) t ≐ zero)
    (p N : PTm k)
    (hb : let x := (realPeriodicBody χp χm).val p (pairT q t)
      Γ ⊢[PRAAx] le (x.pos + x.neg) one) :
    let b := realPowerBody χp χm
    let z := pairT p (pairT q t)
    Γ ⊢[PRAAx] zle (ZT.natLit 0) (b.sum (N + N) z) ⋏
      zle (ZT.natLit 1) (b.sum (succ (N + N)) z) := by
  let f := realPeriodicBody χp χm
  let v := pairT q t
  let b := realPowerBody χp χm
  let z := pairT p v
  let P : Fm PTm (k + 1) :=
    zle (ZT.natLit 0) (b.sum (var 0 + var 0) (Syn.shift z)) ⋏
      zle (ZT.natLit 1) (b.sum (succ (var 0 + var 0)) (Syn.shift z))
  have fromInduction : Γ ⊢[PRAAx] P.subst (Syn.inst N) := by
    refine qfIndUpTo N (P := P) ⟨le_QF _ _, le_QF _ _⟩ ?_ ?_
    · simp only [P, Fm.subst_and, rc_subst_zle, ZT.subst_natLit, rc_subst_sum, PTm.subst_add,
        ConciseIPRA.PTm.subst_succ, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
      have atOne := (real_periodic_multiplicative χp χm hmul honeP honeM).andE₁
      have e := pw_zero (Γ := Γ) p
      have hz : Γ ⊢[PRAAx] ZT.eq (f.val (pw p zero) v) (f.val one v) :=
        congrAdd (congrInst2 f.pos e (.eqRefl v)) (congrInst2 f.neg e.eqSymm (.eqRefl v))
      have firstValue : ZT.toZ Γ (b.val zero z) = 1 :=
        (ZT.toZ_eq (real_power_at χp χm zero p q t)).trans
          ((ZT.toZ_eq hz).trans ((ZT.toZ_eq atOne).trans (by simp)))
      have h0 : Γ ⊢[PRAAx] zle (ZT.natLit 0) (b.sum zero z) := by
        refine zle_of_toZ zero ?_
        simp only [ZT.toZ_natLit, Nat.cast_zero, Q.mk_zero, map_zero, _root_.zero_add, ZB.toZ_sum_zero]
      have h1 : Γ ⊢[PRAAx] zle (ZT.natLit 1) (b.sum (succ zero) z) := by
        refine zle_of_toZ zero ?_
        simp only [ZT.toZ_natLit, Nat.cast_one, Q.mk_zero, map_zero, _root_.add_zero,
          ZB.toZ_sum_succ, ZB.toZ_sum_zero, _root_.zero_add, firstValue]
      have atZero := add_zero (Γ := Γ) (zero : PTm k)
      exact .andI (rc_sum_le_congr b atZero.eqSymm h0) (rc_sum_le_congr b (congrSucc atZero).eqSymm h1)
    · simp only [P, Fm.subst_and, rc_subst_zle, ZT.subst_natLit, rc_subst_sum, PTm.subst_add,
        ConciseIPRA.PTm.subst_succ, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      refine .impI ?_
      let Δ := lt (var 0) (Syn.shift N) :: P :: Γ.map Fm.shift
      let j : PTm (k + 1) := var 0 + var 0
      let z' := pairT (Syn.shift p) (pairT (Syn.shift q) (Syn.shift t))
      have hz' : Syn.shift z = z' := by simp only [z, v, z', shift_pairT]
      have ih : Δ ⊢[PRAAx] P := Prf.hyp1
      have hmul' : Γ.map Fm.shift ⊢[PRAAx] realPeriodicMul χp χm (Syn.shift q) (Syn.shift t) := by
        simpa only [Fm.shift, Syn.shift, rc_subst_mul] using hmul.shift
      have hb' : Γ.map Fm.shift ⊢[PRAAx] le
          ((f.val (Syn.shift p) (pairT (Syn.shift q) (Syn.shift t))).pos +
            (f.val (Syn.shift p) (pairT (Syn.shift q) (Syn.shift t))).neg) one := by
        simpa only [f, ZB.val, Fm.shift, Syn.shift, subst_le, PTm.subst_add, subst_inst2,
          subst_pairT, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using hb.shift
      have hpairs := real_power_pairs_nonneg χp χm (Γ := Δ) hmul'.wk.wk (Syn.shift p) (var 0) hb'.wk.wk
      have h0 : Δ ⊢[PRAAx] zle (ZT.natLit 0) (b.sum j z') := by
        simpa only [P, j, hz'] using ih.andE₁
      have h1 : Δ ⊢[PRAAx] zle (ZT.natLit 1) (b.sum (succ j) z') := by
        simpa only [P, j, hz'] using ih.andE₂
      have stepIndex : Δ ⊢[PRAAx] succ (var 0) + succ (var 0) ≐ succ (succ j) :=
        (succ_add _ _).eqTrans (congrSucc (add_succ _ _))
      have hstep : Δ ⊢[PRAAx]
          zle (ZT.natLit 0) (b.sum (succ (var 0) + succ (var 0)) z') ⋏
          zle (ZT.natLit 1) (b.sum (succ (succ (var 0) + succ (var 0))) z') :=
        .andI (rc_sum_le_congr b stepIndex.eqSymm (rc_sum_add_pair b j z' h0 hpairs.andE₁))
          (rc_sum_le_congr b (congrSucc stepIndex).eqSymm (rc_sum_add_pair b (succ j) z' h1 hpairs.andE₂))
      simpa only [Δ, P, hz'] using hstep
  simpa only [P, Fm.subst_and, rc_subst_zle, ZT.subst_natLit, rc_subst_sum, PTm.subst_add,
    ConciseIPRA.PTm.subst_succ, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using fromInduction

/-- The finite geometric factor `Σ_{j≤e} χ(p^j)` is nonnegative, and at least one for even `e`. -/
theorem real_power_factor_bounds (χp χm : PTm 2) {q t : PTm k}
    (hmul : Γ ⊢[PRAAx] realPeriodicMul χp χm q t)
    (honeP : Γ ⊢[PRAAx] inst2 χp (rem one q) t ≐ one)
    (honeM : Γ ⊢[PRAAx] inst2 χm (rem one q) t ≐ zero)
    (p e : PTm k)
    (hb : let x := (realPeriodicBody χp χm).val p (pairT q t)
      Γ ⊢[PRAAx] le (x.pos + x.neg) one) :
    let b := realPowerBody χp χm
    let z := pairT p (pairT q t)
    Γ ⊢[PRAAx] zle (ZT.natLit 0) (b.sum (succ e) z) ⋏
      ((par e ≐ zero) ⟶ zle (ZT.natLit 1) (b.sum (succ e) z)) := by
  let b := realPowerBody χp χm
  let z := pairT p (pairT q t)
  let halfE := half e
  have atEven := real_power_prefix_bounds χp χm hmul honeP honeM p halfE hb
  have atOdd := real_power_prefix_bounds χp χm hmul honeP honeM p (succ halfE) hb
  have double : Γ ⊢[PRAAx] two * halfE ≐ halfE + halfE := by ipra_ring
  have evenBound : ((par e ≐ zero) :: Γ) ⊢[PRAAx] zle (ZT.natLit 1) (b.sum (succ e) z) :=
    rc_sum_le_congr b (congrSucc ((even_of Prf.hyp0).eqTrans double.wk)).eqSymm atEven.andE₂.wk
  refine .andI (.orE (par_cases e) ?_ ?_) (.impI evenBound)
  · exact le_trans (add_le_add_right (b.sum (succ e) z).neg (zero_le one)) evenBound
  · have h : ((par e ≐ one) :: Γ) ⊢[PRAAx] succ e ≐ succ halfE + succ halfE :=
      congrSucc ((odd_of Prf.hyp0).eqTrans
        ((congrAdd double.wk (.eqRefl _)).eqTrans (succ_eq_add_one _).eqSymm)) |>.eqTrans
        ((succ_add _ _).eqTrans (congrSucc (add_succ _ _))).eqSymm
    exact rc_sum_le_congr b h.eqSymm atOdd.andE₁.wk

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
