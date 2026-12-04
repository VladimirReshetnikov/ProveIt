import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quadratic.QuadraticSmoothingAbel
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quadratic.QuadraticSmoothingMass
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quadratic.QuadraticSmoothingMargin

/-!
# The finite real character margin at one

The exact factorial-cleared reciprocal row is the sum of the grouped smoothing
kernel and its signed error with the same character coefficients. The square
mass lower bound and the Abel error budget then give the finite margin.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra exports
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Totatives (sg_lt)
open LeanProofs.IPRA.Signum (sg_zero sg_succ)

variable {k : Nat} {Γ : List (Fm PTm k)}

private abbrev square (n : PTm k) : PTm k := n * n
private abbrev cube (n : PTm k) : PTm k := square n * n

local notation "𝔞" a:max => Groth.ι (Q.mk _ a)

private def reciprocalWeight : PTm 2 := quo (fact (fstT (var 1))) (succ (var 0))

/-- The `i+1` character term times `Y!/(i+1)`, with parameter `⟨Y,⟨q,t⟩⟩`. -/
def reciprocalCharacterBody (χ : PTm 2) : PTm 2 :=
  AbelParts.agB (LeanProofs.IPRA.sndB (shiftBody (perB χ))) reciprocalWeight

theorem reciprocal_character_at (χ : PTm 2) (i Y z : PTm k) :
    Γ ⊢[PRAAx] inst2 (reciprocalCharacterBody χ) i (pairT Y z) ≐
      inst2 (perB χ) (succ i) z * quo (fact Y) (succ i) := by
  rw [reciprocalCharacterBody, AbelParts.inst2_agB, LeanProofs.IPRA.inst2_sndB, inst2_shiftBody]
  refine congrMul (congrInst2 (perB χ) (.eqRefl _) (snd_pair _ _)) ?_
  simp only [reciprocalWeight, inst2, quo, fact, subst_ap2, subst_fstT, ConciseIPRA.PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrAp2 quoF (congrAp2 _ (fst_pair _ _) (.eqRefl _)) (.eqRefl _)

/-- The literal signed factorial reciprocal row. -/
def reciprocalCharacter (χp χm : PTm 2) : ZB := ⟨reciprocalCharacterBody χp, reciprocalCharacterBody χm⟩

private def kernelWeight : PTm 2 :=
  quadraticSmoothingKernel (succ (var 0)) (fstT (var 1)) (sndT (sndT (var 1)))

private theorem kernel_weight_at (i X Y z : PTm k) :
    Γ ⊢[PRAAx] inst2 kernelWeight i (smoothingParam X Y z) ≐ quadraticSmoothingKernel (succ i) X z := by
  simp only [kernelWeight, quadraticSmoothingKernel, inst2, quo, subst_ap2, subst_pairT, subst_fstT,
    subst_sndT, ConciseIPRA.PTm.subst_succ, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hx := fst_pair (Γ := Γ) X (pairT Y z)
  have hz := Prf.sndE (snd_pair (Γ := Γ) X (pairT Y z))
  exact congrAp2 (sumF (multipleWeight smoothingWeightBody)) (congrAp2 quoF hx (.eqRefl _))
    (congrPairT (.eqRefl _) (congrPairT hx hz))

private def characterWeighted (χp χm w : PTm 2) : ZB :=
  ⟨AbelParts.agB (smoothingCharacterIndex χp) w, AbelParts.agB (smoothingCharacterIndex χm) w⟩

/-- The literal signed smoothing-error row, with the same character coefficients. -/
def reciprocalSmoothingError (χp χm : PTm 2) : ZB := characterWeighted χp χm smoothingErrorWeight

private theorem character_weight_at (χ w : PTm 2) (i X Y z K : PTm k)
    (hK : Γ ⊢[PRAAx] inst2 w i (smoothingParam X Y z) ≐ K) :
    Γ ⊢[PRAAx] inst2 (AbelParts.agB (smoothingCharacterIndex χ) w) i (smoothingParam X Y z) ≐
      inst2 (perB χ) (succ i) z * K := by
  rw [AbelParts.inst2_agB]
  exact congrMul (smoothing_character_index_at χ _ _ _ _) hK

private theorem kernel_zero_after {b X : PTm k} (z : PTm k) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b))
    (h : Γ ⊢[PRAAx] lt X b) : Γ ⊢[PRAAx] quadraticSmoothingKernel b X z ≐ zero :=
  (congrAp2 (sumF (multipleWeight smoothingWeightBody)) (Division.div_mod_of_lt hb h).andE₁ (.eqRefl _)).eqTrans
    (sum_zero _ _)

private theorem kernel_sum_cut (χ : PTm 2) {X Y : PTm k} (z : PTm k) (hXY : Γ ⊢[PRAAx] le X Y) :
    let f := AbelParts.agB (smoothingCharacterIndex χ) kernelWeight
    let w := smoothingParam X Y z
    Γ ⊢[PRAAx] ap2 (sumF f) Y w ≐ ap2 (sumF f) X w := by
  let f := AbelParts.agB (smoothingCharacterIndex χ) kernelWeight
  let w := smoothingParam X Y z
  refine (congrAp2 (sumF f) (eq_add_of_le hXY) (.eqRefl w)).eqTrans
    (sum_cut_add f X (monus Y X) w (.allI ?_))
  simp only [f, w, smoothingParam, shift_pairT, AbelParts.inst2_agB]
  have hx := Order.lt_succ_of_le (le_add_right (Γ := Γ.map Fm.shift) (Syn.shift X) (var 0))
  exact mul_eq_zero_of_right ((kernel_weight_at _ _ _ _).eqTrans
    (kernel_zero_after _ (Common.succ_pos _) hx))

private theorem signed_shift_sum (b : ZB) (X y : PTm k) :
    ZT.toZ Γ (b.sum (succ X) y) =
      ZT.toZ Γ (b.val zero y) + ZT.toZ Γ ((⟨shiftBody b.pos, shiftBody b.neg⟩ : ZB).sum X y) := by
  ipra_lc [ZB.toZ_sum, ZB.toZ_val] natEq (sum_shift b.pos X y) - natEq (sum_shift b.neg X y)

private theorem kernel_character_sum (χp χm : PTm 2) (X Y q t : PTm k) :
    let y := pairT q t
    let v := pairT X (pairT X y)
    Γ ⊢[PRAAx] ZT.eq ((smoothedCharacterBody χp χm).sum (succ X) v)
      ((characterWeighted χp χm kernelWeight).sum X (smoothingParam X Y y)) := by
  let y := pairT q t
  let v := pairT X (pairT X y)
  let b := smoothedCharacterBody χp χm
  let b' : ZB := ⟨shiftBody b.pos, shiftBody b.neg⟩
  let f := characterWeighted χp χm kernelWeight
  have hz : ZT.toZ Γ (b.val zero v) = 0 := by
    rw [ZT.toZ_eq (smoothed_character_at (Γ := Γ) χp χm zero X q t), ZT.toZ_mul, ZT.toZ_ofNat,
      natEq (mul_eq_zero_of_left (Γ := Γ) sg_zero), Q.mk_zero, map_zero]
    ring
  have h := ZB.toZ_sum_congr (Γ := Γ) b' f v (smoothingParam X Y y) X (.allI (.impI (by
    simp only [v, y, smoothingParam, shift_pairT]
    let C := lt (var 0) (Syn.shift X) :: Γ.map Fm.shift
    have read (χ : PTm 2) := natEq (character_weight_at (Γ := C) χ kernelWeight (var 0)
      (Syn.shift X) (Syn.shift Y) (pairT (Syn.shift q) (Syn.shift t)) _ (kernel_weight_at _ _ _ _))
    have regroup := ZT.toZ_eq (smoothed_character_at (Γ := C) χp χm (succ (var 0))
      (Syn.shift X) (Syn.shift q) (Syn.shift t))
    apply ZT.derive
    simp only [b', f, characterWeighted, ZB.toZ_val, inst2_shiftBody]
    rw [← ZB.toZ_val, regroup]
    simp only [ZT.toZ_mul, ZT.toZ_ofNat, natEq (sg_succ (Γ := C) (var 0)),
      Q.mk_mul, map_mul, Q.mk_one, map_one, _root_.one_mul, ZB.toZ_val, realPeriodicBody]
    rw [read χp, read χm, Q.mk_mul, Q.mk_mul, map_mul, map_mul]
    ring)))
  apply ZT.derive
  rw [signed_shift_sum b X v, hz, _root_.zero_add, h]

private theorem smoothed_divisor_as_kernel (χp χm : PTm 2) {X Y : PTm k} (q t : PTm k)
    (hXY : Γ ⊢[PRAAx] le X Y) :
    let y := pairT q t
    Γ ⊢[PRAAx] ZT.eq ((smoothedDivisorBody (realCharDivisorBody χp χm)).sum (succ X) (pairT X y))
      ((characterWeighted χp χm kernelWeight).sum Y (smoothingParam X Y y)) := by
  apply ZT.derive
  rw [ZT.toZ_eq (smoothed_divisor_reindex (Γ := Γ) χp χm X q t),
    ZT.toZ_eq (kernel_character_sum (Γ := Γ) χp χm X Y q t), ZB.toZ_sum, ZB.toZ_sum]
  simp only [characterWeighted, natEq (kernel_sum_cut (Γ := Γ) _ (pairT q t) hXY)]

private def scaledBody (f : PTm 2) : PTm 2 := fstT (var 1) * LeanProofs.IPRA.sndB f

private theorem scaled_body_at (f : PTm 2) (i K z : PTm k) :
    Γ ⊢[PRAAx] inst2 (scaledBody f) i (pairT K z) ≐ K * inst2 f i z := by
  unfold scaledBody
  change Γ ⊢[PRAAx] Syn.subst ![i, pairT K z] (fstT (var 1) * LeanProofs.IPRA.sndB f) ≐ _
  simp only [PTm.subst_mul, subst_fstT, Syn.subst_var, Matrix.cons_val_one]
  change Γ ⊢[PRAAx] fstT (pairT K z) * inst2 (LeanProofs.IPRA.sndB f) i (pairT K z) ≐ _
  rw [LeanProofs.IPRA.inst2_sndB]
  exact congrMul (fst_pair _ _) (congrInst2 f (.eqRefl _) (snd_pair _ _))

private theorem scaled_sum (f : PTm 2) (N K z : PTm k) :
    Γ ⊢[PRAAx] ap2 (sumF (scaledBody f)) N (pairT K z) ≐ K * ap2 (sumF f) N z := by
  refine sum_scale_bounded _ _ N K z (pairT K z) (.allI (.impI ?_))
  simp only [shift_pairT]
  exact scaled_body_at f _ _ _

private theorem reciprocal_row_split (χ : PTm 2) (X Y z : PTm k) :
    let w := smoothingParam X Y z
    let a := smoothingCharacterIndex χ
    Γ ⊢[PRAAx] (two * cube X) * ap2 (sumF (reciprocalCharacterBody χ)) Y (pairT Y z) ≐
      (num 6 * fact Y) * ap2 (sumF (AbelParts.agB a kernelWeight)) Y w +
        ap2 (sumF (AbelParts.agB a smoothingErrorWeight)) Y w := by
  let w := smoothingParam X Y z
  let a := smoothingCharacterIndex χ
  let kr := AbelParts.agB a kernelWeight
  let er := AbelParts.agB a smoothingErrorWeight
  let tr := reciprocalCharacterBody χ
  let D := two * cube X
  let F := num 6 * fact Y
  have he := sum_add2 (Γ := Γ) (scaledBody kr) er (scaledBody tr) (K := Y)
    (x := pairT F w) (x' := w) (z := pairT D (pairT Y z)) (.allI (.impI (by
      simp only [w, smoothingParam, shift_pairT, D, F, cube, square, SumPhi.shift_mul']
      let C := lt (var 0) (Syn.shift Y) :: Γ.map Fm.shift
      let i : PTm (k + 1) := var 0
      let X' := Syn.shift X
      let Y' := Syn.shift Y
      let z' := Syn.shift z
      have erW := (smoothing_error_weight_at (Γ := C) i X' Y' z').eqTrans
        ((congrMul (Totatives.sg_lt Prf.hyp0) (.eqRefl _)).eqTrans (one_mul _))
      let D' := two * cube X'
      let F' := num 6 * fact Y'
      have ht := natEq ((scaled_body_at (Γ := C) tr i D' (pairT Y' z')).eqTrans
        (congrMul (.eqRefl _) (reciprocal_character_at χ i Y' z')))
      have hk := natEq ((scaled_body_at (Γ := C) kr i F' (smoothingParam X' Y' z')).eqTrans
        (congrMul (.eqRefl _) (character_weight_at χ kernelWeight i X' Y' z' _ (kernel_weight_at _ _ _ _))))
      have hr := natEq (character_weight_at (Γ := C) χ smoothingErrorWeight i X' Y' z' _ erW)
      have hs : C ⊢[PRAAx] D' * quo (fact Y') (succ i) ≐
          F' * quadraticSmoothingKernel (succ i) X' z' + quadraticSmoothingError (succ i) X' Y' z' :=
        (quadratic_smoothing_error_bounds (Common.succ_pos i) Prf.hyp0 z').andE₁
      have hf : Syn.shift (fact Y) = fact Y' := by simp [Syn.shift, Y', fact]
      have hn₂ : Syn.shift (two : PTm k) = two := by simp [Syn.shift, two]
      have hn₆ : Syn.shift (num 6 : PTm k) = num 6 := by simp [Syn.shift]
      rw [hf, hn₂, hn₆]
      change C ⊢[PRAAx] inst2 (scaledBody tr) i (pairT D' (pairT Y' z')) ≐
        inst2 (scaledBody kr) i (pairT F' (smoothingParam X' Y' z')) + inst2 er i (smoothingParam X' Y' z')
      apply deriveNat
      rw [ht, Q.mk_add, map_add, hk, hr]
      have hsZ := natEq hs
      ipra_simps
      linear_combination 𝔞 (inst2 (perB χ) (succ i) z') * hsZ)))
  exact (scaled_sum tr Y D (pairT Y z)).eqSymm.eqTrans
    (he.eqTrans (congrAdd (scaled_sum kr Y F w) (.eqRefl _)))

/-- The exact signed reciprocal split for the actual smoothed divisor and error rows. -/
theorem real_char_reciprocal_split (χp χm : PTm 2) {X Y : PTm k} (q t : PTm k)
    (hXY : Γ ⊢[PRAAx] le X Y) :
    let z := pairT q t
    let T := (reciprocalCharacter χp χm).sum Y (pairT Y z)
    let S := (smoothedDivisorBody (realCharDivisorBody χp χm)).sum (succ X) (pairT X z)
    let E := (reciprocalSmoothingError χp χm).sum Y (smoothingParam X Y z)
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (two * cube X) * T) (ZT.ofNat (num 6 * fact Y) * S + E) := by
  have hP := natEq (reciprocal_row_split (Γ := Γ) χp X Y (pairT q t))
  have hM := natEq (reciprocal_row_split (Γ := Γ) χm X Y (pairT q t))
  apply ZT.derive
  rw [ZT.toZ_mul, ZT.toZ_add, ZT.toZ_mul, ZT.toZ_eq (smoothed_divisor_as_kernel χp χm q t hXY)]
  simp only [ZT.toZ_ofNat, ZB.toZ_sum, reciprocalCharacter, reciprocalSmoothingError, characterWeighted]
  simp only [Q.mk_mul, Q.mk_add, map_mul, map_add] at hP hM ⊢
  linear_combination hP - hM


/-- The factorial-cleared finite lower bound `Σ_{b≤Y} χ(b)/b ≥ 3/(8q)` for a real
character with a negative unit, valid at every cutoff `Y≥4q²`. -/
theorem real_char_finite_reciprocal_margin (χp χm : PTm 2) {u q t Y : PTm k}
    (hq : Γ ⊢[PRAAx] le two q)
    (hp : Γ ⊢[PRAAx] realCharMulP χp χm q t)
    (hm : Γ ⊢[PRAAx] realCharMulM χp χm q t)
    (hb : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶
      le (inst2 χp (var 0) (Syn.shift t) + inst2 χm (var 0) (Syn.shift t)) one))
    (h1P : Γ ⊢[PRAAx] inst2 χp (rem one q) t ≐ one)
    (h1M : Γ ⊢[PRAAx] inst2 χm (rem one q) t ≐ zero)
    (hu : Γ ⊢[PRAAx] gcd u q ≐ one) (huq : Γ ⊢[PRAAx] lt u q)
    (huP : Γ ⊢[PRAAx] inst2 χp u t ≐ zero) (huM : Γ ⊢[PRAAx] inst2 χm u t ≐ one)
    (hY : Γ ⊢[PRAAx] le (num 4 * square q) Y) :
    let T := (reciprocalCharacter χp χm).sum Y (pairT Y (pairT q t))
    Γ ⊢[PRAAx] le (num 3 * fact Y + num 8 * q * T.neg) (num 8 * q * T.pos) := by
  let B := ap2 (sumF χm) q t
  let N := two * succ B
  let X := square N
  let y := pairT q t
  let T := (reciprocalCharacter χp χm).sum Y (pairT Y y)
  let S := (smoothedDivisorBody (realCharDivisorBody χp χm)).sum (succ X) (pairT X y)
  let E := (reciprocalSmoothingError χp χm).sum Y (smoothingParam X Y y)
  have hq1 := le_trans Common.one_le_two hq
  have hq' := Common.pos_of_one_le hq1
  have mul := real_periodic_mul χp χm hq1 hp hm
  have hc := real_char_period_cancel χp χm hq hu huq mul huP huM
  have h0 := real_char_zero_cancel χp χm hq huq mul huP huM
  have count := (real_char_prefix_budget χp χm hq' hb hc zero).andE₂
  have hB := smoothing_count_cutoff hq count
  have hN : Γ ⊢[PRAAx] le one N := Common.one_le_mul two (succ B) Common.one_le_two (Common.one_le_succ B)
  have hX : Γ ⊢[PRAAx] le one X := Common.one_le_mul N N hN hN
  have hXY : Γ ⊢[PRAAx] le X Y := by
    have hsq := sq_le_sq (mul_le_mul_left two hB)
    exact le_trans (le_congr (.eqRefl _) (by dsimp only [square]; ipra_ring) hsq) hY
  have hS := real_char_smoothed_mass_lower χp χm hq1 hp hm hb h1P h1M hN
  have hE := real_char_smoothing_error_budget χp χm hq' hb hc h0 hX (le_trans hX hXY)
  have hT := real_char_reciprocal_split χp χm q t hXY
  exact quadratic_margin_from_sums B q (fact Y) S E T hB hS hE hT

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
