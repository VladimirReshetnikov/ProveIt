import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.ComplexQuarticAbel
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Arithmetic.CharPartialSums
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.QuarticTail

/-!
# Exact whole-period cancellation in the complex quartic evaluator

The Gaussian character sum reads the same four natural class counts as
the original character orthogonality proof. At a whole-period endpoint
the exact mean-zero identities eliminate the Abel boundary term.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComplexQuarticCharacterSums

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (code zeroCode)
open GaussianRationalHorner (ofGaussian qadd qzero ofGaussian_represents ofGaussian_canonical canonical_unique represents_congr)
open GaussianRationalSyntheticDivision (qadd_congr)
open ComplexQuarticAbel (classBody characterWindow variationWindow)
open ComplexQuarticEvaluator (classCode finiteValue data)

variable {k : Nat} {Γ : List (Fm PTm k)}

private def classCount (χ : PTm 2) (start L m : PTm k) : PTm k :=
  ap2 (sumF (offB (perB χ))) L (pairT (succ start) (pairT (qchP m) m))

private def parts (a b c d : PTm k) : PTm k := code ⟨a,c⟩ ⟨b,d⟩

private def counted (start L m : PTm k) : PTm k := ofGaussian
  (parts (classCount quartC0 start L m) (classCount quartC1 start L m)
    (classCount quartC2 start L m) (classCount quartC3 start L m)) one

ipra_subst classCount [qchP]
ipra_subst parts [ComplexLogarithmRemainder.subst_code, ZT.subst]
ipra_subst counted

private theorem parts_congr {a b c d e f g h : PTm k}
    (ha : Γ ⊢[PRAAx] a ≐ e) (hb : Γ ⊢[PRAAx] b ≐ f) (hc : Γ ⊢[PRAAx] c ≐ g) (hd : Γ ⊢[PRAAx] d ≐ h) :
    Γ ⊢[PRAAx] parts a b c d ≐ parts e f g h := by
  ipra_congr (parts (var 0) (var 1) (var 2) (var 3) : PTm 4) with [ha,hb,hc,hd]

private theorem class_body_at (i K p m a b tpos tneg den : PTm k) : Γ ⊢[PRAAx]
    inst2 classBody i (data K p m a b tpos tneg den) ≐ ofGaussian (classCode m (succ i)) one := by
  let x := data K p m a b tpos tneg den
  have read : Γ ⊢[PRAAx] sndT (fstT (fstT x)) ≐ m :=
    (congrSnd ((congrFst (fst_pair _ _)).eqTrans (fst_pair _ _))).eqTrans (snd_pair _ _)
  simp only [classBody, inst2, GaussianRationalHorner.subst_ofGaussian, ComplexQuarticEvaluator.subst_classCode,
    subst_fstT, subst_sndT, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, one]
  ipra_congr (ofGaussian (classCode (var 0) (var 1)) one : PTm 2) with [read,.eqRefl _]

private theorem count_step (χ : PTm 2) (start L m : PTm k) : Γ ⊢[PRAAx]
    classCount χ start (succ L) m ≐ classCount χ start L m + inst2 χ (rem (succ (start+L)) (qchP m)) m :=
  (sum_succ' (offB (perB χ)) L _).eqTrans (congrAdd (.eqRefl _)
    ((offPer_at χ L (succ start) (qchP m) m).eqTrans
      (congrInst2 χ (congrAp2 remF (by ipra_ring) (.eqRefl _)) (.eqRefl _))))

private theorem ofGaussian_one_congr {a b : PTm k} (h : Γ ⊢[PRAAx] a ≐ b) : Γ ⊢[PRAAx]
    ofGaussian a one ≐ ofGaussian b one := by
  ipra_congr (ofGaussian (var 0) one : PTm 1) with [h]

private theorem counted_zero (start m : PTm k) : Γ ⊢[PRAAx] counted start zero m ≐ qzero := by
  have z (χ : PTm 2) : Γ ⊢[PRAAx] classCount χ start zero m ≐ zero := sum_zero _ _
  have h : Γ ⊢[PRAAx] ofGaussian zeroCode one ≐ qzero :=
    canonical_unique _ _ zeroCode one (ofGaussian_canonical _ _ (le_refl one))
      GaussianRationalSyntheticDivision.qzero_canonical (le_refl one)
      (ofGaussian_represents _ _ (le_refl one)) (GaussianRationalHorner.zero_represents one)
  exact (ofGaussian_one_congr (parts_congr (z quartC0) (z quartC1) (z quartC2) (z quartC3))).eqTrans h

private theorem counted_succ (start L m : PTm k) : Γ ⊢[PRAAx]
    qadd (counted start L m) (ofGaussian (classCode m (succ (start+L))) one) ≐ counted start (succ L) m := by
  let s := parts (classCount quartC0 start L m) (classCount quartC1 start L m)
    (classCount quartC2 start L m) (classCount quartC3 start L m)
  let c := rem (succ (start+L)) (qchP m)
  let z := classCode m (succ (start+L))
  let u := parts (classCount quartC0 start L m + inst2 quartC0 c m) (classCount quartC1 start L m + inst2 quartC1 c m)
    (classCount quartC2 start L m + inst2 quartC2 c m) (classCount quartC3 start L m + inst2 quartC3 c m)
  have he : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (ComplexLogarithmRemainder.add s z) u := by
    apply GaussianRootAlgebra.equal_of_values
    · simp only [s, z, u, parts, classCode, c, GaussianRootAlgebra.re_add, ComplexLogarithmRemainder.eval_re_code]
      simp only [ZT.toZ, Q.mk_add, map_add]
      ring
    · simp only [s, z, u, parts, classCode, c, GaussianRootAlgebra.im_add, ComplexLogarithmRemainder.eval_im_code]
      simp only [ZT.toZ, Q.mk_add, map_add]
      ring
  have h1 : Γ ⊢[PRAAx] le one (one : PTm k) := le_refl one
  have rep := GaussianRationalHorner.qadd_represents _ _ s z one h1 (ofGaussian_represents _ _ h1) (ofGaussian_represents _ _ h1)
  have merged : Γ ⊢[PRAAx] qadd (counted start L m) (ofGaussian z one) ≐ ofGaussian u one :=
    canonical_unique _ _ u one (GaussianRationalHorner.qadd_canonical _ _) (ofGaussian_canonical _ _ h1) h1
      (represents_congr (.eqRefl _) he (.eqRefl _) rep) (ofGaussian_represents _ _ h1)
  exact merged.eqTrans (ofGaussian_one_congr
    (parts_congr (count_step quartC0 start L m) (count_step quartC1 start L m)
      (count_step quartC2 start L m) (count_step quartC3 start L m)).eqSymm)

private def law (start L K p m a b tpos tneg den : PTm k) : Fm PTm k :=
  characterWindow L (pairT start (data K p m a b tpos tneg den)) ≐ counted start L m

ipra_subst law [characterWindow, GaussianRationalFiniteSum.subst_sum, ComplexQuarticEvaluator.subst_data]

private theorem character_sums (start L K p m a b tpos tneg den : PTm k) : Γ ⊢[PRAAx]
    law start L K p m a b tpos tneg den := by
  let s := Syn.shift start
  let K' := Syn.shift K
  let p' := Syn.shift p
  let m' := Syn.shift m
  let a' := Syn.shift a
  let b' := Syn.shift b
  let tp := Syn.shift tpos
  let tm := Syn.shift tneg
  let d := Syn.shift den
  have all : Γ ⊢[PRAAx] .all (law s (var 0) K' p' m' a' b' tp tm d) := by
    ipra_qfind [subst_law,s,K',p',m',a',b',tp,tm,d]
    · exact (GaussianRationalFiniteSum.sum_zero _ _).eqTrans (counted_zero start m).eqSymm
    · let Δ := law s (var 0) K' p' m' a' b' tp tm d :: Γ.map Fm.shift
      have h : Δ ⊢[PRAAx] law s (var 0) K' p' m' a' b' tp tm d := Prf.hyp0
      have read := (offB_at (Γ := Δ)
        classBody (var 0) s (data K' p' m' a' b' tp tm d)).eqTrans (class_body_at _ _ _ _ _ _ _ _ _)
      exact (GaussianRationalFiniteSum.sum_succ _ _ _).eqTrans
        ((qadd_congr h read).eqTrans (counted_succ s (var 0) m'))
  simpa only [subst_law, s, K', p', m', a', b', tp, tm, d, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using all.allE L

/-- The actual character prefix of any offset window is bounded by four times the modulus. -/
theorem character_window_bound (start L K p m a b tpos tneg den : PTm k)
    (hp : Γ ⊢[PRAAx] Primes.prime (qchP m)) : Γ ⊢[PRAAx]
    GaussianRationalMetric.bounded (characterWindow L (pairT start (data K p m a b tpos tneg den))) (num 4*qchP m) one := by
  let q := qchP m
  let g : PTm 2 := var 1
  let s := succ start
  let A := classCount quartC0 start L m
  let B := classCount quartC1 start L m
  let C := classCount quartC2 start L m
  let D := classCount quartC3 start L m
  let z := parts A B C D
  have hg : Γ ⊢[PRAAx] .all (le (inst2 g (succ (var 0)) (Syn.shift one)) (inst2 g (var 0) (Syn.shift one))) := by
    exact .allI (le_refl _)
  have raw := quartic_weighted_window g hp (.eqRefl _) hg s L
  have same (χ : PTm 2) : Γ ⊢[PRAAx] quarticWindowSum χ g q m one s L ≐ classCount χ start L m := by
    refine sum_congr_bounded _ _ _ _ L (.allI (.impI ?_))
    simp only [shift_pairT, cps_sh_one]
    refine (tailB_at χ _ _ _ _ _ _).eqTrans ?_
    rw [cps_inst2_var1]
    exact (Common.mul_one_right _).eqTrans (offPer_at χ _ _ _ _).eqSymm
  have normRead : Γ ⊢[PRAAx] GaussianL1.norm1 z ≐ gnorm A B C D :=
    congrAdd (Foundations.GapDecision.zabs_congr (ComplexLogarithmRemainder.eval_re_code (Γ := Γ) ⟨A,C⟩ ⟨B,D⟩))
      (Foundations.GapDecision.zabs_congr (ComplexLogarithmRemainder.eval_im_code (Γ := Γ) ⟨A,C⟩ ⟨B,D⟩))
  have hn : Γ ⊢[PRAAx] le (GaussianL1.norm1 z) (num 4*q) :=
    le_congr ((congrAdd (cps_absd_congr (same quartC0) (same quartC2))
      (cps_absd_congr (same quartC1) (same quartC3))).eqTrans normRead.eqSymm)
      (Common.mul_one_right _) raw
  exact GaussianRationalReciprocal.bound_congr (character_sums start L K p m a b tpos tneg den).eqSymm (.eqRefl _) (.eqRefl _)
    (GaussianRationalMetric.bounded_of_cleared _ z one _ one (le_refl one) (le_refl one)
      (ofGaussian_represents _ _ (le_refl one))
      (le_congr (by ipra_ring) (by dsimp only [q]; ipra_ring)
        (le_trans (GaussianL1.normSq_le_norm1_square z) (Common.mul_le_mul hn hn))))

private theorem periodic_prefix (χ : PTm 2) (m J : PTm k) (hp : Γ ⊢[PRAAx] Primes.prime (qchP m)) : Γ ⊢[PRAAx]
    ap2 (sumF (perB χ)) (succ (qchP m*J)) (pairT (qchP m) m) ≐
      J*ap2 (sumF χ) (qchP m) m+inst2 χ zero m := by
  let q := qchP m
  have hq := prime_eq_succ_pred hp
  have ht : Γ ⊢[PRAAx] lt zero q := lt_congr (.eqRefl _) hq.eqSymm (zero_lt_succ _)
  have remZero : Γ ⊢[PRAAx] rem (q*J) q ≐ zero := Multiplicative.rem_eq' hq (add_zero _).eqSymm ht
  exact (sum_succ' _ _ _).eqTrans (congrAdd (per_block χ J m hq)
    ((perB_at χ (q*J) q m).eqTrans (congrInst2 χ remZero (.eqRefl _))))

private theorem count_whole_periods (χ : PTm 2) (m J L : PTm k) (hp : Γ ⊢[PRAAx] Primes.prime (qchP m)) :
    Γ ⊢[PRAAx] classCount χ (qchP m*J) (qchP m*L) m ≐ L*ap2 (sumF χ) (qchP m) m := by
  let q := qchP m
  have split := natEq (sum_split (perB χ) (succ (q*J)) (q*L) (pairT q m) (Γ := Γ))
  have left := natEq (periodic_prefix χ m J hp)
  have right := natEq ((congrAp2 (sumF (perB χ)) (by ipra_ring : Γ ⊢[PRAAx] succ (q*J)+q*L ≐ succ (q*(J+L)))
    (.eqRefl _)).eqTrans (periodic_prefix χ m (J+L) hp))
  unfold classCount
  apply deriveNat
  ipra_simps
  linear_combination -split+right-left

/-- At any aligned window of whole periods the actual Gaussian character sum is zero. -/
theorem character_window_zero (J L K p m a b tpos tneg den : PTm k) (hp : Γ ⊢[PRAAx] Primes.prime (qchP m)) :
    Γ ⊢[PRAAx] characterWindow (qchP m*L) (pairT (qchP m*J) (data K p m a b tpos tneg den)) ≐ qzero := by
  let q := qchP m
  have eqparts (χ ψ : PTm 2) (he : Γ ⊢[PRAAx] ap2 (sumF χ) q m ≐ ap2 (sumF ψ) q m) :=
    (count_whole_periods χ m J L hp).eqTrans ((congrMul (.eqRefl _) he).eqTrans (count_whole_periods ψ m J L hp).eqSymm)
  have e := natEq (eqparts quartC0 quartC2 (quart_mean_re hp (.eqRefl _)))
  have f := natEq (eqparts quartC1 quartC3 (quart_mean_im hp (.eqRefl _)))
  have hz : Γ ⊢[PRAAx] GaussianRootAlgebra.equal
      (parts (classCount quartC0 (q*J) (q*L) m) (classCount quartC1 (q*J) (q*L) m)
        (classCount quartC2 (q*J) (q*L) m) (classCount quartC3 (q*J) (q*L) m)) zeroCode := by
    apply GaussianRootAlgebra.equal_of_values
    · simp only [parts, ComplexLogarithmRemainder.eval_re_code, GaussianRootAlgebra.re_zero]
      exact sub_eq_zero.mpr e
    · simp only [parts, ComplexLogarithmRemainder.eval_im_code, GaussianRootAlgebra.im_zero]
      exact sub_eq_zero.mpr f
  exact (character_sums (q*J) (q*L) K p m a b tpos tneg den).eqTrans
    (GaussianRationalHorner.canonical_unique _ _ zeroCode one (ofGaussian_canonical _ _ (le_refl one))
      GaussianRationalSyntheticDivision.qzero_canonical (le_refl one)
      (represents_congr (.eqRefl _) hz (.eqRefl _) (ofGaussian_represents _ _ (le_refl one)))
      (GaussianRationalHorner.zero_represents one))

/-- Whole periods give the exact Abel correction sum for the literal complex cutoff difference. -/
theorem whole_period_abel (J L K p m a b tpos tneg den : PTm k) (hp : Γ ⊢[PRAAx] Primes.prime (qchP m)) :
    let q := qchP m
    Γ ⊢[PRAAx] GaussianRationalMetric.qsub (finiteValue (q*J+q*L) K p m a b tpos tneg den)
      (finiteValue (q*J) K p m a b tpos tneg den) ≐
    variationWindow (q*L) (pairT (q*J) (data K p m a b tpos tneg den)) :=
  ComplexQuarticAbel.window_abel_zero_boundary _ _ _ _ _ _ _ _ _ _ (character_window_zero J L K p m a b tpos tneg den hp)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComplexQuarticCharacterSums
