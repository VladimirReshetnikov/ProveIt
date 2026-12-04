import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RealCharSmoothingMass
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Convolution.ConvSummatory

/-!
# Regrouping the smoothed character divisor sum

The weighted summatory convolution reverses the finite divisor sum with a weight at the
product of the two factors. The change of quotient at each dividend gives the same bounded
induction used by the unweighted summatory convolution.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.DirichletLeibniz (cvB cv_at)
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (one_inst)
open LeanProofs.IPRA.AnalyticNumberTheory.SummatoryPhi (quo_lt_self quo_succ_readback)
open LeanProofs.IPRA.AnalyticNumberTheory.DivisorSplit (pos_of_dvd)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_of_dvd')
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)

variable {k : Nat} {Γ : List (Fm PTm k)}

local notation "𝔞" a:max => Groth.ι (Q.mk _ a)

/-- The weight `w` sampled at positive multiples of a divisor stored in the parameter. -/
def multipleWeight (w : PTm 2) : PTm 2 :=
  Syn.subst ![fstT (var 1) * succ (var 0), sndT (var 1)] w

theorem multiple_weight_at (w : PTm 2) (j d z : PTm k) :
    Γ ⊢[PRAAx] inst2 (multipleWeight w) j (pairT d z) ≐ inst2 w (d * succ j) z := by
  simp only [inst2, multipleWeight, subst_reindex2, PTm.subst_mul, subst_fstT, subst_sndT,
    ConciseIPRA.PTm.subst_succ, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrInst2 w (congrMul (fst_pair _ _) (.eqRefl _)) (snd_pair _ _)

/-- The `d` row of the weighted divisor summatory function, with parameter `⟨X,z⟩`. -/
def weightedDivisorRow (a w : PTm 2) : PTm 2 :=
  (sg (var 0) * LeanProofs.IPRA.sndB a) *
    ap2 (sumF (multipleWeight w)) (quo (fstT (var 1)) (var 0)) (pairT (var 0) (sndT (var 1)))

theorem weighted_divisor_row_at (a w : PTm 2) (d X z : PTm k) :
    Γ ⊢[PRAAx] inst2 (weightedDivisorRow a w) d (pairT X z) ≐
      (sg d * inst2 a d z) * ap2 (sumF (multipleWeight w)) (quo X d) (pairT d z) := by
  have he : inst2 (weightedDivisorRow a w) d (pairT X z) =
      (sg d * inst2 a d (sndT (pairT X z))) *
        ap2 (sumF (multipleWeight w)) (quo (fstT (pairT X z)) d) (pairT d (sndT (pairT X z))) := by
    unfold weightedDivisorRow LeanProofs.IPRA.sndB
    simp [inst2, Signum.sg, subst_reindex2]
  rw [he]
  exact congrMul (congrMul (.eqRefl _) (congrInst2 a (.eqRefl _) (snd_pair _ _)))
    (congrAp2 _ (congrAp2 quoF (fst_pair _ _) (.eqRefl _)) (congrPairT (.eqRefl _) (snd_pair _ _)))

/-- The Dirichlet convolution with the constant-one body, weighted at the dividend. -/
def weightedConvolutionBody (a w : PTm 2) : PTm 2 := w * cvF a one

private theorem inst_weighted_convolution (a w : PTm 2) (n z : PTm k) :
    inst2 (weightedConvolutionBody a w) n z = inst2 w n z * DirichletLeibniz.conv a one n z := by
  unfold weightedConvolutionBody
  change Syn.subst ![n, z] (w * cvF a one) = _
  rw [PTm.subst_mul]
  exact congrArg (inst2 w n z * ·) (inst2_cvF a one n z)

private def weightedDivisorTerm (a w : PTm 2) : PTm 2 :=
  Syn.subst ![fstT (var 1), sndT (var 1)] w * cvB a one

private theorem weighted_divisor_term_scale (a w : PTm 2) (d n z : PTm k) :
    Γ ⊢[PRAAx] inst2 (weightedDivisorTerm a w) d (pairT n z) ≐
      inst2 w n z * inst2 (cvB a one) d (pairT n z) := by
  simp only [weightedDivisorTerm, inst2, PTm.subst_mul, subst_reindex2, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_one]
  exact congrMul (congrInst2 w (fst_pair _ _) (snd_pair _ _)) (.eqRefl _)

private theorem weighted_divisor_term_at (a w : PTm 2) (d n z : PTm k) :
    Γ ⊢[PRAAx] inst2 (weightedDivisorTerm a w) d (pairT n z) ≐
      inst2 w n z * ((sg d * eqb (rem n d) zero) * inst2 a d z) := by
  have h := cv_at (Γ := Γ) a one d n z
  rw [one_inst] at h
  exact (weighted_divisor_term_scale a w d n z).eqTrans
    (congrMul (.eqRefl _) (h.eqTrans (congrMul (.eqRefl _) (Common.mul_one_right _))))

private theorem weighted_divisor_row_step (a w : PTm 2) (d x z : PTm k) :
    Γ ⊢[PRAAx] inst2 (weightedDivisorRow a w) d (pairT (succ x) z) ≐
      inst2 (weightedDivisorRow a w) d (pairT x z) + inst2 (weightedDivisorTerm a w) d (pairT (succ x) z) := by
  refine (weighted_divisor_row_at a w _ _ _).eqTrans (.eqTrans ?_
    (congrAdd (weighted_divisor_row_at a w _ _ _) (weighted_divisor_term_at a w _ _ _)).eqSymm)
  have step := quo_succ_readback (Γ := Γ) x d
  let W := multipleWeight w
  refine .orE (eq_or_ne (rem (succ x) d) zero) ?_ ?_
  · have hd : (dvd d (succ x) :: Γ) ⊢[PRAAx] dvd d (succ x) := Prf.hyp0
    have e := eqb_of_eq hd
    have q := step.wk.eqTrans ((congrAdd (.eqRefl _) e).eqTrans (succ_eq_add_one _).eqSymm)
    have hmul := eq_of_dvd' (pos_of_dvd (Common.succ_pos x) hd) hd
    have hval := (multiple_weight_at w (quo x d) d z).eqTrans
      (congrInst2 w ((congrMul (.eqRefl _) q.eqSymm).eqTrans hmul.eqSymm) (.eqRefl _))
    have hs := (congrAp2 (sumF W) q (.eqRefl _)).eqTrans
      ((sum_succ' _ _ _).eqTrans (congrAdd (.eqRefl _) hval))
    ipra_lc 𝔞 (sg d) * 𝔞 (inst2 a d z) * (natEq hs - 𝔞 (inst2 w (succ x) z) * natEq e)
  · have hd : (neg (dvd d (succ x)) :: Γ) ⊢[PRAAx] neg (dvd d (succ x)) := Prf.hyp0
    have e := eqb_of_ne hd
    have q := step.wk.eqTrans ((congrAdd (.eqRefl _) e).eqTrans (add_zero _))
    have hs := congrAp2 (sumF W) q (.eqRefl (pairT d z))
    ipra_lc 𝔞 (sg d) * 𝔞 (inst2 a d z) * (natEq hs - 𝔞 (inst2 w (succ x) z) * natEq e)

private theorem weighted_convolution_term_sum (a w : PTm 2) (n z : PTm k) :
    Γ ⊢[PRAAx] inst2 (weightedConvolutionBody a w) n z ≐
      ap2 (sumF (weightedDivisorTerm a w)) (succ n) (pairT n z) := by
  rw [inst_weighted_convolution]
  refine (sum_scale_bounded (weightedDivisorTerm a w) (cvB a one) (succ n)
    (inst2 w n z) (pairT n z) (pairT n z) (.allI (.impI ?_))).eqSymm
  simp only [shift_pairT, MobiusInversion.shift_inst2]
  exact weighted_divisor_term_scale a w _ _ _

private abbrev weightedSummatory (a w : PTm 2) (x z : PTm k) : Fm PTm k :=
  ap2 (sumF (weightedConvolutionBody a w)) (succ x) z ≐
    ap2 (sumF (weightedDivisorRow a w)) (succ x) (pairT x z)

private theorem weighted_summatory_step (a w : PTm 2) (x z : PTm k)
    (ih : Γ ⊢[PRAAx] weightedSummatory a w x z) :
    Γ ⊢[PRAAx] weightedSummatory a w (succ x) z := by
  let g := weightedDivisorRow a w
  have left := sum_succ' (Γ := Γ) (weightedConvolutionBody a w) (succ x) z
  have term := weighted_convolution_term_sum (Γ := Γ) a w (succ x) z
  have rows := sum_add2 (Γ := Γ) g (weightedDivisorTerm a w) g (K := succ (succ x))
    (x := pairT x z) (x' := pairT (succ x) z) (z := pairT (succ x) z) (.allI (.impI (by
      simp only [shift_pairT, shift_succ'']
      exact weighted_divisor_row_step a w _ _ _)))
  have old := sum_succ' (Γ := Γ) g (succ x) (pairT x z)
  have hv := (weighted_divisor_row_at (Γ := Γ) a w (succ x) x z).eqTrans
    (mul_eq_zero_of_right ((congrAp2 _ (quo_lt_self x) (.eqRefl _)).eqTrans (sum_zero _ _)))
  ipra_lc [weightedSummatory, g] natEq left + natEq ih + natEq term - natEq rows - natEq old - natEq hv

private theorem weighted_summatory_open (a w : PTm 2) :
    ([] : List (Fm PTm 2)) ⊢[PRAAx] weightedSummatory a w (var 0) (var 1) := by
  ipra_ind [weightedSummatory, subst_ap2, subst_pairT]
  · have left := sum_singleton (Γ := ([] : List (Fm PTm 1))) (weightedConvolutionBody a w) (var 0)
    rw [inst_weighted_convolution] at left
    have right := sum_singleton (Γ := ([] : List (Fm PTm 1))) (weightedDivisorRow a w) (pairT zero (var 0))
    have zeroRow := (weighted_divisor_row_at (Γ := ([] : List (Fm PTm 1))) a w zero zero (var 0)).eqTrans
      (mul_eq_zero_of_left (mul_eq_zero_of_left sg_zero))
    exact (left.eqTrans (mul_eq_zero_of_right (DirichletLeibniz.conv_zero a one (var 0)))).eqTrans
      (right.eqTrans zeroRow).eqSymm
  · exact weighted_summatory_step a w _ _ Prf.hyp0

/-- Regroup a weighted divisor sum over the first factor and its positive complementary multiples. -/
theorem weighted_convolution_summatory (a w : PTm 2) (x z : PTm k) :
    Γ ⊢[PRAAx] ap2 (sumF (weightedConvolutionBody a w)) (succ x) z ≐
      ap2 (sumF (weightedDivisorRow a w)) (succ x) (pairT x z) := by
  have h := inst (Γ := Γ) (weighted_summatory_open a w) (![x, z] : Fin 2 → PTm k)
  simpa [weightedSummatory] using h


private theorem conv_one_snd (a : PTm 2) (n X y : PTm k) :
    Γ ⊢[PRAAx] DirichletLeibniz.conv (LeanProofs.IPRA.sndB a) one n (pairT X y) ≐
      DirichletLeibniz.conv a one n y := by
  refine sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  simp only [shift_pairT]
  let C := lt (var 0) (Syn.shift (succ n)) :: Γ.map Fm.shift
  have left := cv_at (Γ := C) (LeanProofs.IPRA.sndB a) one (var 0) (Syn.shift n)
    (pairT (Syn.shift X) (Syn.shift y))
  have right := cv_at (Γ := C) a one (var 0) (Syn.shift n) (Syn.shift y)
  rw [LeanProofs.IPRA.inst2_sndB, one_inst] at left
  rw [one_inst] at right
  exact left.eqTrans ((congrMul (.eqRefl _) (congrMul (congrInst2 a (.eqRefl _) (snd_pair _ _))
    (.eqRefl _))).eqTrans right.eqSymm)

private theorem convolution_zero_on_right (a : PTm 2) (n y : PTm k) :
    Γ ⊢[PRAAx] DirichletLeibniz.conv a zero n y ≐ zero := by
  refine sum_zero_of_bounded _ _ _ (.allI (.impI ?_))
  simp only [shift_pairT]
  have h := cv_at (Γ := lt (var 0) (Syn.shift (succ n)) :: Γ.map Fm.shift)
    a zero (var 0) (Syn.shift n) (Syn.shift y)
  simp only [inst2, ConciseIPRA.PTm.subst_zero] at h
  exact h.eqTrans (mul_eq_zero_of_right (mul_zero _))

private theorem convolution_sg (a : PTm 2) (n y : PTm k) :
    Γ ⊢[PRAAx] sg n * DirichletLeibniz.conv a one n y ≐ DirichletLeibniz.conv a one n y := by
  refine .orE (zero_or_succ n) ?_ ?_
  · have hn : ((n ≐ zero) :: Γ) ⊢[PRAAx] n ≐ zero := Prf.hyp0
    exact (mul_eq_zero_of_left ((congrSg hn).eqTrans sg_zero)).eqTrans
      ((congrAp2 (sumF (cvB a one)) (congrSucc hn) (congrPairT hn (.eqRefl _))).eqTrans
        (DirichletLeibniz.conv_zero a one y)).eqSymm
  · exact (congrMul ((congrSg Prf.hyp0).eqTrans (sg_succ _)) (.eqRefl _)).eqTrans (one_mul _)

private theorem toZ_real_divisor (χp χm : PTm 2) (n q t : PTm k) :
    let f := realPeriodicBody χp χm
    let y := pairT q t
    ZT.toZ Γ ((realCharDivisorBody χp χm).val n y) =
      𝔞 (DirichletLeibniz.conv f.pos one n y) - 𝔞 (DirichletLeibniz.conv f.neg one n y) := by
  dsimp only
  rw [ZT.toZ_eq (real_char_divisor_at (Γ := Γ) χp χm n q t), ConvolutionSignedAlgebra.toZ_convolution]
  simp only [ZB.ofNat, natEq (convolution_zero_on_right (Γ := Γ) _ n (pairT q t)), Q.mk_zero, map_zero,
    _root_.add_zero, _root_.sub_zero]

private def signedWeightedConv (χp χm : PTm 2) : ZB :=
  let f := realPeriodicBody χp χm
  ⟨weightedConvolutionBody (LeanProofs.IPRA.sndB f.pos) smoothingWeightBody,
    weightedConvolutionBody (LeanProofs.IPRA.sndB f.neg) smoothingWeightBody⟩

private theorem smoothed_divisor_weighted_conv (χp χm : PTm 2) (n X q t : PTm k) :
    let z := pairT X (pairT q t)
    Γ ⊢[PRAAx] ZT.eq ((smoothedDivisorBody (realCharDivisorBody χp χm)).val n z)
      ((signedWeightedConv χp χm).val n z) := by
  let f := realPeriodicBody χp χm
  let y := pairT q t
  have hp := natEq (convolution_sg (Γ := Γ) f.pos n y)
  have hm := natEq (convolution_sg (Γ := Γ) f.neg n y)
  simp only [Q.mk_mul, map_mul] at hp hm
  apply ZT.derive
  rw [ZT.toZ_eq (smoothed_divisor_at (Γ := Γ) (realCharDivisorBody χp χm) n X (pairT q t)),
    ZT.toZ_mul, ZT.toZ_ofNat, toZ_real_divisor (Γ := Γ) χp χm n q t]
  simp only [ZB.toZ_val, signedWeightedConv, inst_weighted_convolution,
    natEq (conv_one_snd (Γ := Γ) _ n X (pairT q t)),
    natEq (smoothing_weight_at (Γ := Γ) n X (pairT q t)), Q.mk_mul, map_mul]
  linear_combination 𝔞 (monus X n) * 𝔞 (monus X n) * (hp - hm)

/-- The numerator of `K(b/X)`, summed over the positive multiples of `b` at most `X`. -/
def quadraticSmoothingKernel (b X z : PTm k) : PTm k :=
  ap2 (sumF (multipleWeight smoothingWeightBody)) (quo X b) (pairT b (pairT X z))

theorem quadratic_kernel_term (j b X z : PTm k) :
    Γ ⊢[PRAAx] inst2 (multipleWeight smoothingWeightBody) j (pairT b (pairT X z)) ≐
      monus X (b * succ j) * monus X (b * succ j) :=
  (multiple_weight_at _ j b (pairT X z)).eqTrans (smoothing_weight_at _ _ _)

/-- The signed periodic character multiplied by the quadratic smoothing kernel. -/
def smoothedCharacterBody (χp χm : PTm 2) : ZB :=
  let f := realPeriodicBody χp χm
  ⟨weightedDivisorRow (LeanProofs.IPRA.sndB f.pos) smoothingWeightBody,
    weightedDivisorRow (LeanProofs.IPRA.sndB f.neg) smoothingWeightBody⟩

theorem smoothed_character_at (χp χm : PTm 2) (d X q t : PTm k) :
    let y := pairT q t
    Γ ⊢[PRAAx] ZT.eq ((smoothedCharacterBody χp χm).val d (pairT X (pairT X y)))
      (ZT.ofNat (sg d * quadraticSmoothingKernel d X y) * (realPeriodicBody χp χm).val d y) := by
  have part (a : PTm 2) := natEq (weighted_divisor_row_at (Γ := Γ) (LeanProofs.IPRA.sndB a)
    smoothingWeightBody d X (pairT X (pairT q t)))
  have read (a : PTm 2) := natEq (congrInst2 (Γ := Γ) a (.eqRefl d) (snd_pair X (pairT q t)))
  apply ZT.derive
  simp only [ZT.toZ_mul, ZT.toZ_ofNat, ZB.toZ_val, smoothedCharacterBody, part, LeanProofs.IPRA.inst2_sndB,
    read, Q.mk_mul, map_mul, quadraticSmoothingKernel]
  ring

/-- Reverse the literal signed smoothed divisor sum into the character-weighted kernel sum. -/
theorem smoothed_divisor_reindex (χp χm : PTm 2) (X q t : PTm k) :
    let z := pairT X (pairT q t)
    Γ ⊢[PRAAx] ZT.eq ((smoothedDivisorBody (realCharDivisorBody χp χm)).sum (succ X) z)
      ((smoothedCharacterBody χp χm).sum (succ X) (pairT X z)) := by
  let z := pairT X (pairT q t)
  have weighted := ZB.toZ_sum_congr (Γ := Γ) (smoothedDivisorBody (realCharDivisorBody χp χm))
    (signedWeightedConv χp χm) z z (succ X) (.allI (.impI (by
      simp only [z, shift_pairT]
      exact smoothed_divisor_weighted_conv χp χm _ _ _ _)))
  have part (a : PTm 2) := natEq (weighted_convolution_summatory (Γ := Γ) (LeanProofs.IPRA.sndB a)
    smoothingWeightBody X z)
  apply ZT.derive
  rw [weighted]
  simp only [ZB.toZ_sum, signedWeightedConv, smoothedCharacterBody, part]
  rfl

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
