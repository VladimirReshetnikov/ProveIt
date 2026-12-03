import IPRADerivations.AnalyticNumberTheory.GRH.PrincipalTaylorCommonHead
import IPRADerivations.AnalyticNumberTheory.GRH.PrincipalPoleAligned
import IPRADerivations.AnalyticNumberTheory.GRH.GaussianPeriodicSums
import IPRADerivations.AnalyticNumberTheory.GRH.ComplexQuarticShellTail

/-! Subtract the exact coprime density from the original principal
unit table. Every complete period is then zero in the object theory. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalMeanFreeTable

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (totBody inst2_tot)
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

private theorem natural_radius (a : PTm n) : Γ ⊢[PRAAx] GaussianRationalNaturalScale.naturalPoint a ≐ radiusPoint a one := by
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

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalMeanFreeTable
