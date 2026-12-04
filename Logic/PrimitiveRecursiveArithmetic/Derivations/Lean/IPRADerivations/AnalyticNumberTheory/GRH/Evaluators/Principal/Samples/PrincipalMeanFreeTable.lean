import IPRADerivations.Probability.Expectation
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorCommonHead
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Bounds.PrincipalPoleAligned
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Gaussian.GaussianPeriodicSums
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.ComplexQuarticShellTail

/-! Subtract the exact coprime density from the original principal
unit table. Every complete period is then zero in the object theory. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalMeanFreeTable

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (totBody inst2_tot)
open LeanProofs.IPRA.Probability.Variance (ad)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode sequence_length subst_sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (qzero qmul)
open GaussianRationalMetric (qsub bounded)
open GaussianRationalReciprocal (bound_congr bounded_difference_one)
open GaussianRationalSyntheticDivision (qsub_congr qadd_congr qmul_congr)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalQuadratureDifference (differenceBody difference_body_at finite_sum_difference)
open GaussianRationalRiemannRefinement (constantBody constant_entry constant_sum)
open GaussianRationalNaturalScale (natScale_as_product natural_point_represents)
open GaussianRationalHorner (canonical_unique represents_congr ofGaussian_canonical positive_product)
open GaussianRootAlgebra (equal equal_of_values re_scale im_scale re_one im_one)
open GaussianCoefficientNormOrder (qsub_self)
open GaussianCoefficientNameBounds (bounded_radius_mono_one)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_congr radius_represents radius_bounded
  radius_multiply subst_radiusPoint)
open GaussianEulerIncompleteFactorialDenominator (radius_add_same)
open GaussianEulerWeightedHalfDecay (radius_rescale)
open RawExponentTableProgram (totientT)
open PrincipalTaylorCommonHead (unitSample unitTable unit_entry subst_unitTable)
open PrincipalTaylorPoleCorrection (mean mean_bounded subst_mean)
open CharacterMeanZeroTable (rowBody row_body_at)
open GaussianPeriodicSums (rowRadius periodicBody periodicWindow whole_window_zero window_bound)
open ComplexQuarticAbel (productBody)
open ComplexQuarticShellTail (monotoneDropRows)
open GaussianAbelVariation (prefixRadius weightDifference zero_boundary_scaled_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def bitCount (q m : PTm n) : PTm n := ap2 (sumF totBody) m q

ipra_subst bitCount

private def countLaw (q m : PTm n) : Fm PTm n :=
  sum rowBody m (unitTable q) ≐ radiusPoint (bitCount q m) one

ipra_subst countLaw

private theorem count_step (q i : PTm n) (hi : Γ ⊢[PRAAx] lt i q) (ih : Γ ⊢[PRAAx] countLaw q i) :
    Γ ⊢[PRAAx] countLaw q (succ i) := by
  have bit : Γ ⊢[PRAAx] bitCount q (succ i) ≐ bitCount q i+eqb (gcd i q) one := by
    change Γ ⊢[PRAAx] ap2 (sumF totBody) (succ i) q ≐ ap2 (sumF totBody) i q+eqb (gcd i q) one
    rw [← inst2_tot i q]
    exact LeanProofs.IPRA.sum_succ totBody i q
  have row : Γ ⊢[PRAAx] inst2 rowBody i (unitTable q) ≐ unitSample q i := by
    rw [row_body_at]
    exact unit_entry q i hi
  exact (GaussianRationalFiniteSum.sum_succ rowBody i (unitTable q)).eqTrans
    ((qadd_congr ih row).eqTrans ((radius_add_same _ _ _ (le_refl one)).eqTrans
      (radius_congr bit.eqSymm (.eqRefl _))))

private theorem count_prefix (q m : PTm n) (hm : Γ ⊢[PRAAx] le m q) : Γ ⊢[PRAAx] countLaw q m := by
  let P := countLaw (Syn.shift q) (var 0)
  have h : Γ ⊢[PRAAx] P.subst (Syn.inst m) := by
    refine qfIndAtMost hm trivial ?_ ?_
    · ipra_ind_simp [P,subst_countLaw,Syn.subst_inst_shift]
      exact (GaussianRationalFiniteSum.sum_zero rowBody (unitTable q)).eqTrans
        (radius_congr (LeanProofs.IPRA.sum_zero totBody q).eqSymm (.eqRefl _))
    · ipra_ind_simp [P,subst_countLaw,subst_repl_shift]
      exact .impI (count_step _ _ Prf.hyp0 Prf.hyp1)
  ipra_simpa_inst [P,subst_countLaw] using h

/-- The sum of the literal Gaussian unit rows is the exact natural
totient because the two programs use the same residue indices. -/
theorem unit_cycle_sum (q : PTm n) :
    Γ ⊢[PRAAx] sum rowBody q (unitTable q) ≐ radiusPoint (totientT q) one :=
  count_prefix q q (le_refl _)

private theorem count_interval_bound (m N q : PTm n) (hmn : Γ ⊢[PRAAx] le m N) :
    Γ ⊢[PRAAx] le (bitCount q m) (bitCount q N) ⋏
      le (bitCount q N+m) (bitCount q m+N) := by
  let L := monus N m
  let f := offB totBody
  let y := pairT m q
  let F := ap2 (sumF f) L y
  have e := (congrAp2 (sumF totBody) (eq_add_of_le hmn) (.eqRefl q)).eqTrans (sum_split totBody m L q)
  have small : Γ ⊢[PRAAx] le F L := by
    apply le_congr (.eqRefl _) (Common.mul_one_right _)
    apply sum_le_uniform_bound
    refine .allI (.impI ?_)
    let S := Syn.shift m
    let Q := Syn.shift q
    let i : PTm (n+1) := var 0
    let Δ := lt i (Syn.shift L) :: Γ.map Fm.shift
    have r := inst2_offB_pair (Γ := Δ) totBody i S Q
    rw [inst2_tot] at r
    simpa only [Δ,y,f,S,Q,i,Syn.shift,subst_pairT,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using
      le_congr r.eqSymm (.eqRefl _) (Common.eqb_le_one _ _)
  have later : Γ ⊢[PRAAx] bitCount q N ≐ bitCount q m+F := e
  have split := natEq (eq_add_of_le hmn)
  have actual := natEq later
  exact .andI (le_congr (.eqRefl _) later.eqSymm (le_add_right _ _)) (by
    ipra_le sl small using linear_combination split - actual)

private theorem count_le (q m : PTm n) : Γ ⊢[PRAAx] le (bitCount q m) m := by
  refine le_congr (.eqRefl _) (Common.mul_one_right _) (sum_le_uniform_bound totBody ?_)
  refine .allI (.impI ?_)
  rw [inst2_tot]
  simpa only [Syn.shift, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
    using (Common.eqb_le_one (gcd (var 0) (Syn.shift q)) one)

private theorem centered_numerator_bound (q m : PTm n) (hmq : Γ ⊢[PRAAx] le m q) :
    let k := bitCount q m
    let M := totientT q
    Γ ⊢[PRAAx] le (num 4*LeanProofs.IPRA.Probability.Variance.ad (q*k) (m*M)) (q*q) := by
  intro k M
  let C := monus q M
  let r := monus m k
  let nt := fun v => Groth.ι (IPRA.Q.mk Γ v)
  have hK : Γ ⊢[PRAAx] le k m := count_le q m
  have hkM : Γ ⊢[PRAAx] le k M := (count_interval_bound m q q hmq).andE₁
  have hMq : Γ ⊢[PRAAx] le M q := count_le q q
  have hsM : Γ ⊢[PRAAx] q ≐ M+C := eq_add_of_le hMq
  have hsk : Γ ⊢[PRAAx] m ≐ k+r := eq_add_of_le hK
  have eq := natEq hsM
  have ek := natEq hsk
  have hr : Γ ⊢[PRAAx] le r C := by
    have h : Γ ⊢[PRAAx] le (M+m) (k+q) := (count_interval_bound m q q hmq).andE₂
    ipra_le sl h using linear_combination ek - eq
  have hq2 : Γ ⊢[PRAAx] le (num 4*(M*C)) (q*q) :=
    le_congr (by ipra_ring)
      (congrMul (eq_add_of_le hMq).eqSymm (eq_add_of_le hMq).eqSymm)
      (LeanProofs.IPRA.Probability.Expectation.four_mul_le M C)
  have pos : Γ ⊢[PRAAx] le (num 4*(q*k)) (q*q+num 4*(m*M)) := by
    ipra_le sl hq2 + 4*nt C*sl hkM + 4*nt M*sl hK using
      linear_combination -4*nt k*eq
  have hrm : Γ ⊢[PRAAx] le r m := Common.monus_le_self _ _
  have neg : Γ ⊢[PRAAx] le (num 4*(m*M)) (q*q+num 4*(q*k)) := by
    ipra_le sl hq2 + 4*nt M*sl hr + 4*nt C*sl hrm using
      linear_combination 4*(nt m-nt r)*eq - 4*nt q*ek
  refine (le_total (q*k) (m*M)).orE ?_ ?_
  · let Δ := le (q*k) (m*M) :: Γ
    have h : Δ ⊢[PRAAx] le (q*k) (m*M) := Prf.hyp0
    have e := natEq (eq_add_of_le h)
    have z := natEq h
    ipra_le sl neg.wk using
      try dsimp only [ad]
      try ipra_simps
      linear_combination 4*e - 4*z
  · let Δ := le (m*M) (q*k) :: Γ
    have h : Δ ⊢[PRAAx] le (m*M) (q*k) := Prf.hyp0
    have e := natEq (eq_add_of_le h)
    have z := natEq h
    ipra_le sl pos.wk using
      try dsimp only [ad]
      try ipra_simps
      linear_combination 4*e - 4*z


def centeredTable (q : PTm n) : PTm n :=
  sequence (differenceBody rowBody constantBody) q (pairT (unitTable q) (mean q))

ipra_subst centeredTable [subst_sequence]

theorem centered_length (q : PTm n) :
    Γ ⊢[PRAAx] length (centeredTable q) ≐ q := sequence_length _ _ _

theorem centered_entry (q i : PTm n) (hi : Γ ⊢[PRAAx] lt i q) :
    Γ ⊢[PRAAx] entry (centeredTable q) i ≐ qsub (unitSample q i) (mean q) := by
  have r := sequence_decode (differenceBody rowBody constantBody) (x := pairT (unitTable q) (mean q)) hi
  have e := (difference_body_at (Γ := Γ) rowBody constantBody i (unitTable q) (mean q))
  simp only [row_body_at,constant_entry] at e
  exact r.eqTrans (e.eqTrans (qsub_congr (unit_entry q i hi) (.eqRefl _)))

theorem natural_radius (a : PTm n) : Γ ⊢[PRAAx] GaussianRationalNaturalScale.naturalPoint a ≐ radiusPoint a one := by
  have eq : Γ ⊢[PRAAx] equal (ComplexLogarithmRemainder.scale a ComplexLogarithmRemainder.oneCode) (radiusNumerator a) := by
    apply equal_of_values
    all_goals
      simp only [radiusNumerator,re_scale,im_scale,re_one,im_one,
        ComplexLogarithmRemainder.eval_re_code,ComplexLogarithmRemainder.eval_im_code,ZT.toZ_ofNat]
      try ipra_simps
      ring
  exact canonical_unique _ _ _ one (ofGaussian_canonical _ _ (le_refl _))
    (ofGaussian_canonical _ _ (le_refl _)) (le_refl _)
    (represents_congr (.eqRefl _) eq (.eqRefl _) (natural_point_represents a)) (radius_represents a one (le_refl _))

private theorem density_sum (q : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] sum constantBody q (mean q) ≐ radiusPoint (totientT q) one := by
  let U := totientT q
  exact (constant_sum (mean q) q).eqTrans ((natScale_as_product q (mean q)).eqTrans
    ((qmul_congr (natural_radius q) (.eqRefl _)).eqTrans ((radius_multiply q one U q (le_refl one) hq).eqTrans
      ((radius_congr (mul_comm q U) (.eqRefl _)).eqTrans (radius_rescale U one q (le_refl one) hq)))))

/-- The actual centered table sums to the canonical zero code. -/
theorem centered_cycle_zero (q : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] sum rowBody q (centeredTable q) ≐ qzero := by
  let f := differenceBody rowBody constantBody
  let x := pairT (unitTable q) (mean q)
  have fold : Γ ⊢[PRAAx] sum rowBody q (centeredTable q) ≐ sum f q x := by
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    simpa only [centeredTable,f,x,Syn.shift,subst_sequence,row_body_at] using
      sequence_decode f (x := Syn.shift x) Prf.hyp0
  exact fold.eqTrans ((finite_sum_difference rowBody constantBody q (unitTable q) (mean q)).eqTrans
    ((qsub_congr (unit_cycle_sum q) (density_sum q hq)).eqTrans (qsub_self _)))

theorem centered_rows (q : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] rowRadius rowBody q (centeredTable q) two one := by
  refine .allI (.impI ?_)
  let Q := Syn.shift q
  let i : PTm (n+1) := var 0
  let Δ := lt i Q :: Γ.map Fm.shift
  have hqs : Δ ⊢[PRAAx] le one Q := (Order.shift_one_le hq).wk
  have bit : Δ ⊢[PRAAx] bounded (unitSample Q i) one one :=
    bounded_radius_mono_one (Common.eqb_le_one _ _) (radius_bounded _ _ (le_refl one))
  have b : Δ ⊢[PRAAx] bounded (entry (centeredTable Q) i) two one :=
    bound_congr (centered_entry Q i (Prf.hyp0 : Δ ⊢[PRAAx] lt i Q)).eqSymm
      (by ipra_ring) (.eqRefl _) (bounded_difference_one bit (mean_bounded Q hqs))
  simpa only [Δ,Q,i,Syn.shift,subst_centeredTable,row_body_at,two,one,
    ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using b


private theorem centered_partial_read (q m : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hmq : Γ ⊢[PRAAx] le m q) :
    Γ ⊢[PRAAx] sum rowBody m (centeredTable q) ≐
      qsub (radiusPoint (q*bitCount q m) q) (radiusPoint (m*totientT q) q) := by
  let f := differenceBody rowBody constantBody
  let x := pairT (unitTable q) (mean q)
  have fold : Γ ⊢[PRAAx] sum rowBody m (centeredTable q) ≐ sum f m x := by
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    let i : PTm (n+1) := var 0
    let Δ := lt i (Syn.shift m) :: Γ.map Fm.shift
    have hs : Δ ⊢[PRAAx] le (Syn.shift m) (Syn.shift q) := by
      simpa only [Δ, Fm.shift, Syn.shift, subst_le] using hmq.shift.wk
    have hi : Δ ⊢[PRAAx] lt i (Syn.shift q) := lt_of_lt_of_le Prf.hyp0 hs
    simpa only [Δ,i,centeredTable,f,x,Syn.shift,subst_sequence,row_body_at] using
      sequence_decode f (x := Syn.shift x) hi
  have count := (count_prefix q m hmq).eqTrans
    ((radius_rescale (bitCount q m) one q (le_refl one) hq).eqSymm.eqTrans
      (radius_congr (mul_comm _ _) (one_mul _)))
  have density : Γ ⊢[PRAAx] sum constantBody m (mean q) ≐ radiusPoint (m*totientT q) q :=
    (constant_sum (mean q) m).eqTrans ((natScale_as_product m (mean q)).eqTrans
      ((qmul_congr (natural_radius m) (.eqRefl _)).eqTrans
        ((radius_multiply m one (totientT q) q (le_refl one) hq).eqTrans
          (radius_congr (.eqRefl _) (one_mul _)))))
  exact fold.eqTrans ((finite_sum_difference rowBody constantBody m (unitTable q) (mean q)).eqTrans
    (qsub_congr count density))

private theorem centered_partial_cap (q m : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hmq : Γ ⊢[PRAAx] le m q) :
    Γ ⊢[PRAAx] bounded (sum rowBody m (centeredTable q)) q (num 4) := by
  let x := q*bitCount q m
  let y := m*totientT q
  let u : ZT n := ⟨x,y⟩
  let G := GaussianRootAlgebra.sub (radiusNumerator x) (radiusNumerator y)
  let B := ComplexLogarithmRemainder.code u (ZT.ofNat zero)
  have e : Γ ⊢[PRAAx] equal G B := by
    apply equal_of_values
    · rw [GaussianRootAlgebra.re_sub]
      dsimp only [G,B,radiusNumerator]
      rw [ComplexLogarithmRemainder.eval_re_code, ComplexLogarithmRemainder.eval_re_code,
        ComplexLogarithmRemainder.eval_re_code]
      simp only [u, ZT.toZ, ZT.ofNat]
      ipra_simps
      ring
    · rw [GaussianRootAlgebra.im_sub]
      dsimp only [G,B,radiusNumerator]
      rw [ComplexLogarithmRemainder.eval_im_code, ComplexLogarithmRemainder.eval_im_code,
        ComplexLogarithmRemainder.eval_im_code]
      simp only [ZT.toZ, ZT.ofNat]
      ipra_simps
      ring
  have square : Γ ⊢[PRAAx] ComplexLogarithmRemainder.normSq B ≐ ad x y*ad x y := by
    apply deriveNat
    rw [ComplexLogarithmRemainder.normSq_code]
    have z := sq_nat (Γ := Γ) u
    simp only [ZT.toZ_sq] at z
    simp only [ZT.toZ_ofNat]
    ipra_simps
    simpa only [u, _root_.add_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using z
  have bound := centered_numerator_bound q m hmq
  have hbb : Γ ⊢[PRAAx] le ((num 4*num 4)*(ad x y*ad x y)) ((q*q)*(q*q)) :=
    le_congr (by ipra_ring) (.eqRefl _) (Common.mul_le_mul bound bound)
  have hb : Γ ⊢[PRAAx] le ((num 4*num 4)*ComplexLogarithmRemainder.normSq B) ((q*q)*(q*q)) :=
    le_congr (congrMul (.eqRefl _) square.eqSymm) (.eqRefl _) hbb
  have hrep := GaussianRationalMetric.qsub_represents _ _ _ _ q hq
    (radius_represents x q hq) (radius_represents y q hq)
  exact bound_congr (centered_partial_read q m hq hmq).eqSymm (.eqRefl _) (.eqRefl _)
    (GaussianRationalMetric.bounded_of_cleared _ _ _ _ _ hq (Common.one_le_succ (num 3))
      (represents_congr (.eqRefl _) e (.eqRefl _) hrep) hb)

private theorem centered_prefix_cap (q m : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] bounded (GaussianPeriodicSums.periodicPrefix rowBody m q (centeredTable q)) q (num 4) :=
  bound_congr (GaussianPeriodicSums.prefix_remainder rowBody m q (centeredTable q) hq
    (centered_cycle_zero q hq)).eqSymm (.eqRefl _) (.eqRefl _)
    (centered_partial_cap q (rem m q) hq
      (le_of_lt (Multiplicative.rem_lt' (Common.pos_of_one_le hq) m)))

/-- The mean-free window bound uses the quarter-period discrepancy of
each prefix, including windows crossing a period boundary. -/
theorem centered_window_half (q A N : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] bounded (periodicWindow rowBody A N q (centeredTable q)) q two := by
  have h4 : Γ ⊢[PRAAx] le one (num 4) := Common.one_le_succ (num 3)
  have raw := GaussianMonicResidualRadius.bounded_difference_same_den _ _ _ _ _ h4
    (centered_prefix_cap q (A+N) hq) (centered_prefix_cap q A hq)
  exact GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _ h4 Common.one_le_two
    (le_congr (by ipra_ring) (.eqRefl _) (le_refl _))
    (bound_congr (GaussianPeriodicSums.window_eq_prefix_difference rowBody A N q (centeredTable q))
      (.eqRefl _) (.eqRefl _) raw)

/-- Every complete window vanishes, and every finite window has an
integer radius independent of its starting index and length. -/
theorem centered_window_zero (q A L : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] periodicWindow rowBody A (q*L) q (centeredTable q) ≐ qzero :=
  whole_window_zero rowBody A L q (centeredTable q) hq (centered_cycle_zero q hq)

theorem centered_window_bound (q A N : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] bounded (periodicWindow rowBody A N q (centeredTable q)) (two*(q*two)) one :=
  window_bound rowBody A N q (centeredTable q) two one hq (le_refl _) (centered_cycle_zero q hq)
    (centered_rows q hq)

def windowBody : PTm 2 := inst2 (offB (periodicBody rowBody)) (var 0) (fstT (var 1))

def windowData (q start x : PTm n) : PTm n :=
  pairT (pairT start (pairT q (centeredTable q))) x

ipra_subst windowData

theorem window_row (q start x i : PTm n) :
    Γ ⊢[PRAAx] inst2 windowBody i (windowData q start x) ≐
      inst2 (offB (periodicBody rowBody)) i (pairT start (pairT q (centeredTable q))) := by
  change Γ ⊢[PRAAx] Syn.subst ![i,windowData q start x] windowBody ≐ _
  simp only [windowBody,subst_inst2,subst_fstT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact congrInst2 (offB (periodicBody rowBody)) (.eqRefl i) (fst_pair _ _)

theorem window_sum (q start x N : PTm n) :
    Γ ⊢[PRAAx] sum windowBody N (windowData q start x) ≐ periodicWindow rowBody start N q (centeredTable q) := by
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  simpa only [Syn.shift,subst_windowData,subst_pairT,subst_centeredTable] using
    window_row (Syn.shift q) (Syn.shift start) (Syn.shift x) (var 0)

theorem weighted_window (g v : PTm 2) (q start L x y P B E : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hE : Γ ⊢[PRAAx] le one E)
    (hDrops : Γ ⊢[PRAAx] monotoneDropRows (weightDifference g) v (q*L) (windowData q start x) y P B E) :
    let cap := two*(q*two)
    Γ ⊢[PRAAx] bounded (sum (productBody windowBody g) (q*L) (windowData q start x))
      (cap*P*monus (inst2 v zero y) (inst2 v (q*L) y)+(q*L)*(cap*B)) E := by
  let cap := two*(q*two)
  let N := q*L
  have hz := (window_sum q start x N).eqTrans (centered_window_zero q start L hq)
  have hp : Γ ⊢[PRAAx] prefixRadius windowBody N (windowData q start x) cap one := by
    refine .allI (.impI ?_)
    let sh (t : PTm n) := Syn.shift t
    let i : PTm (n+1) := var 0
    let Δ := lt i (sh N) :: Γ.map Fm.shift
    have r := centered_window_bound (Γ := Δ) (sh q) (sh start) (succ i) (Order.shift_one_le hq).wk
    have e := window_sum (Γ := Δ) (sh q) (sh start) (sh x) (succ i)
    simpa only [Δ,sh,i,N,cap,Syn.shift,subst_windowData,PTm.subst_mul,two,one,
      ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using bound_congr e.eqSymm (.eqRefl _) (.eqRefl _) r
  exact bound_congr (.eqRefl _) (.eqRefl _) (one_mul E)
    (zero_boundary_scaled_bound windowBody g v N (windowData q start x) y cap one P B E
      (le_refl one) hE hz hp hDrops)

/-- The quarter-period prefix discrepancy pays the actual weighted
full-period window with magnitude q/2. -/
theorem weighted_window_half (g v : PTm 2) (q start L x y P B E : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hE : Γ ⊢[PRAAx] le one E)
    (hDrops : Γ ⊢[PRAAx] monotoneDropRows (weightDifference g) v (q*L) (windowData q start x) y P B E) :
    Γ ⊢[PRAAx] bounded (sum (productBody windowBody g) (q*L) (windowData q start x))
      (q*P*monus (inst2 v zero y) (inst2 v (q*L) y)+(q*L)*(q*B)) (two*E) := by
  let N := q*L
  have hz := (window_sum q start x N).eqTrans (centered_window_zero q start L hq)
  have hp : Γ ⊢[PRAAx] prefixRadius windowBody N (windowData q start x) q two := by
    refine .allI (.impI ?_)
    let sh (t : PTm n) := Syn.shift t
    let i : PTm (n+1) := var 0
    let Δ := lt i (sh N) :: Γ.map Fm.shift
    have r := centered_window_half (Γ := Δ) (sh q) (sh start) (succ i) (Order.shift_one_le hq).wk
    have e := window_sum (Γ := Δ) (sh q) (sh start) (sh x) (succ i)
    simpa only [Δ,sh,i,N,Syn.shift,subst_windowData,PTm.subst_mul,two,one,
      ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using bound_congr e.eqSymm (.eqRefl _) (.eqRefl _) r
  exact zero_boundary_scaled_bound windowBody g v N (windowData q start x) y q two P B E
    Common.one_le_two hE hz hp hDrops

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalMeanFreeTable
