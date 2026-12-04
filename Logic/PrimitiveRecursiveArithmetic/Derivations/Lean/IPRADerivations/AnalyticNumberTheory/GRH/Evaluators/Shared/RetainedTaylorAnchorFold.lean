import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Taylor.NonprincipalTaylorCoefficientCauchy
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Taylor.NonprincipalTaylorMeanCorrection
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Taylor.NonprincipalExponentTaylorTable

/-! # The exact Dirichlet fold at the original integral Taylor anchor -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedTaylorAnchorFold

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry entry_congr)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open NonprincipalTaylorCoefficientProgram (coefficient cutoff valuePrecision)
open NonprincipalTaylorWeightBounds (weight summand_factor)
open NonprincipalExponentCoefficient (valueTable scheduledExponentCoefficient scheduledExponentCoefficient_canonical)
open NonprincipalExponentTaylorTable (scheduledTable scheduled_length scheduled_lookup)
open QuarticTaylorCoefficientProgram (anchor logStage negativeLog)
open QuarticTaylorBudgets (termCountFor termCountFor_positive coefficientPrecisionFor)
open CharacterRootPhaseCutoffs (phasePrecisionFloor productBudget)
open GaussianRationalHorner
  (qzero qadd qmul subst_qmul ofGaussian ofGaussian_canonical hornerF horner_succ evaluate)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr qmul_zero_right)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianRationalReciprocal (power_zero)
open ComplexLogarithmRemainder (oneCode subst_oneCode)
open GaussianRationalFiniteSum (sum sum_congr_bounded)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianCoefficientNameBounds (unit unit_positive)
open GeneratedExponentTables (block count)
open LeanProofs.IPRA.Analysis.Products (fact)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The integral reciprocal is exact before multiplying a retained character row. -/
def reciprocal (a N : PTm n) : PTm n := ofGaussian oneCode (pw N a)

ipra_subst reciprocal [subst_oneCode]

def summand (C q a N : PTm n) : PTm n :=
  qmul (entry C (rem N q)) (reciprocal a N)

ipra_subst summand [subst_entry]

def data (C q a : PTm n) : PTm n := pairT C (pairT q a)

def body : PTm 2 :=
  summand (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (succ (var 0))

def fold (C N q a : PTm n) : PTm n := sum body N (data C q a)

ipra_subst data
ipra_subst fold

theorem body_at (C q a i : PTm n) :
    Γ ⊢[PRAAx] inst2 body i (data C q a) ≐ summand C q a (succ i) := by
  have p : Γ ⊢[PRAAx] sndT (data C q a) ≐ pairT q a := snd_pair _ _
  have f : Γ ⊢[PRAAx] fstT (data C q a) ≐ C := fst_pair _ _
  simp only [body,inst2,subst_summand,subst_fstT,subst_sndT,ConciseIPRA.PTm.subst_succ,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (summand (var 0) (var 1) (var 2) (var 3) : PTm 4) with
    [f,(congrFst p).eqTrans (fst_pair _ _),
      (congrSnd p).eqTrans (snd_pair _ _),.eqRefl _]

theorem weight_zero (p a N : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] weight p a zero N ≐ reciprocal a N := by
  let D := pw N a
  have hD : Γ ⊢[PRAAx] le one D := GaussianFactorBudget.power_positive N a hN
  have den : Γ ⊢[PRAAx] D*fact zero ≐ D :=
    (congrMul (.eqRefl _) (fact_zero zero)).eqTrans (Common.mul_one_right D)
  have denEq : Γ ⊢[PRAAx] ofGaussian oneCode (D*fact zero) ≐ reciprocal a N := by
    unfold reciprocal
    ipra_congr (ofGaussian oneCode (var 0) : PTm 1) with [den]
  exact (qmul_congr denEq (power_zero (negativeLog p N))).eqTrans
    (qmul_one_right _ (ofGaussian_canonical _ _ hD))

/-- Degree zero removes the original logarithm sample exactly at every cutoff. -/
theorem coefficient_zero (C N p q a : PTm n) :
    Γ ⊢[PRAAx] coefficient C N p q a zero ≐ fold C N q a := by
  unfold coefficient fold
  apply GaussianRationalFiniteSum.sum_congr_bounded
  refine .allI (.impI ?_)
  let sh (t : PTm n) := Syn.shift t
  let i : PTm (n+1) := var 0
  let Δ := lt i (sh N) :: Γ.map Fm.shift
  have left := NonprincipalTaylorCoefficientProgram.body_at (Γ := Δ) i (sh C) (sh p) (sh q) (sh a) zero
  have factor := summand_factor (Γ := Δ) (sh C) (sh p) (sh q) (sh a) zero (succ i)
  have e := qmul_congr (Γ := Δ) (.eqRefl (entry (sh C) (rem (succ i) (sh q))))
    (weight_zero (sh p) (sh a) (succ i) (Common.one_le_succ i))
  simpa only [sh,i,Δ,Syn.shift,NonprincipalTaylorCoefficientProgram.subst_data,subst_data,
    ConciseIPRA.PTm.subst_zero] using
    left.eqTrans (factor.eqTrans (e.eqTrans (body_at (sh C) (sh q) (sh a) i).eqSymm))

/-- Horner evaluation at the original center reads the last stored coefficient. -/
theorem scheduled_at_center (C q h J k : PTm n) :
    let s := coefficientPrecisionFor q J k
    let N := cutoff q J s
    let V := valueTable C q h (valuePrecision q J s zero)
    Γ ⊢[PRAAx] evaluate (scheduledTable C q h J k) qzero ≐ fold V N q (anchor J) := by
  let s := coefficientPrecisionFor q J k
  let N := cutoff q J s
  let V := valueTable C q h (valuePrecision q J s zero)
  let M := termCountFor q J k
  let j := pred M
  let T := scheduledTable C q h J k
  let a := scheduledExponentCoefficient C q h J s zero
  have hm : Γ ⊢[PRAAx] M ≐ succ j := Common.pos_of_one_le (termCountFor_positive q J k)
  have hi : Γ ⊢[PRAAx] lt j M := lt_congr (.eqRefl _) hm.eqSymm (le_refl (succ j))
  have zeroDegree : Γ ⊢[PRAAx] monus M (succ j) ≐ zero :=
    (congrMonus hm (.eqRefl _)).eqTrans (monus_self (succ j))
  have last : Γ ⊢[PRAAx] entry T j ≐ a :=
    (scheduled_lookup C q h J k j hi).eqTrans (by
      ipra_congr (scheduledExponentCoefficient (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
        with [.eqRefl C,.eqRefl q,.eqRefl h,.eqRefl J,.eqRefl s,zeroDegree])
  have len : Γ ⊢[PRAAx] length T ≐ succ j := (scheduled_length C q h J k).eqTrans hm
  have step : Γ ⊢[PRAAx] evaluate T qzero ≐ qadd qzero a :=
    (congrAp3 hornerF len (.eqRefl T) (.eqRefl qzero)).eqTrans
      ((horner_succ T qzero j).eqTrans (qadd_congr (qmul_zero_right _) last))
  exact step.eqTrans ((GaussianRationalSyntheticDivision.qzero_add a
    (scheduledExponentCoefficient_canonical C q h J s zero)).eqTrans
      (coefficient_zero V N (logStage N zero s) q (anchor J)))

/-- At a shared root clock, later exact Dirichlet cutoffs differ by the
already checked inverse-square tail modulus. -/
theorem retained_cutoff_distance (q b N L t J : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hb : Γ ⊢[PRAAx] lt b (count q))
    (hN : Γ ⊢[PRAAx] le one N) :
    let T := entry (block q) b
    let V := valueTable (sndT T) q (fstT T) t
    Γ ⊢[PRAAx] distanceBounded (fold V (N+L) q (anchor J)) (fold V N q (anchor J))
      (pw (num 3) (num 8)) N := by
  let T := entry (block q) b
  let V := valueTable (sndT T) q (fstT T) t
  exact distance_congr (coefficient_zero V (N+L) zero q (anchor J))
    (coefficient_zero V N zero q (anchor J)) (.eqRefl _) (.eqRefl _)
    (NonprincipalTaylorCutoffTail.retained_cutoff_distance q b N L t zero J zero hq hb hN)

/-- Two samples of the same cutoff pay only the exact root-table error. -/
theorem retained_root_clock_distance (q b N p t u J : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hb : Γ ⊢[PRAAx] lt b (count q))
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor u) p) (hpt : Γ ⊢[PRAAx] le p t) :
    let T := entry (block q) b
    let V (c : PTm n) := valueTable (sndT T) q (fstT T) c
    Γ ⊢[PRAAx] distanceBounded (fold (V t) N q (anchor J)) (fold (V p) N q (anchor J))
      (N*productBudget) (unit u) := by
  let T := entry (block q) b
  let V (c : PTm n) := valueTable (sndT T) q (fstT T) c
  have rows := RetainedCharacterTablePrecision.retained_table_distance q b p t u hq hb hp hpt
  have d := NonprincipalTaylorMeanCorrection.coefficient_distance (V t) (V p)
    N zero q (anchor J) zero productBudget (unit u) hq (unit_positive u) rows
  have e : Γ ⊢[PRAAx] N*(pw N zero*productBudget) ≐ N*productBudget :=
    congrMul (.eqRefl _) ((congrMul (pw_zero N) (.eqRefl _)).eqTrans (one_mul _))
  exact distance_congr (coefficient_zero (V t) N zero q (anchor J))
    (coefficient_zero (V p) N zero q (anchor J)) e (.eqRefl _) d

open GaussianRationalFiniteSum (sum_index_congr)
open GaussianRationalDistanceOrder
  (distance_radius_mono distance_radius_mono_den distance_symmetric distance_triangle_same)

/-- The two cutoffs and the two root clocks may be chosen independently.
Each root clock pays the bit length of its own cutoff. -/
theorem retained_joint_distance (q b N M p t v J : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hb : Γ ⊢[PRAAx] lt b (count q))
    (hn : Γ ⊢[PRAAx] le (unit v) N) (hm : Γ ⊢[PRAAx] le (unit v) M)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor (GaussianRootSchedule.binaryLength N+v)) p)
    (ht : Γ ⊢[PRAAx] le (phasePrecisionFloor (GaussianRootSchedule.binaryLength M+v)) t) :
    let T := entry (block q) b
    let V (c : PTm n) := valueTable (sndT T) q (fstT T) c
    let R : PTm n := pw (num 3) (num 8)
    Γ ⊢[PRAAx] distanceBounded (fold (V p) N q (anchor J)) (fold (V t) M q (anchor J))
      (productBudget+(R+(R+productBudget))) (unit v) := by
  let T := entry (block q) b
  let V (c : PTm n) := valueTable (sndT T) q (fstT T) c
  let c := p+t
  let R : PTm n := pw (num 3) (num 8)
  let vN := GaussianRootSchedule.binaryLength N+v
  let vM := GaussianRootSchedule.binaryLength M+v
  let FN := fold (V c) N q (anchor J)
  let FM := fold (V c) M q (anchor J)
  let FNM := fold (V c) (N+M) q (anchor J)
  let D := unit v
  have d : Γ ⊢[PRAAx] le one D := unit_positive v
  have pay (K : PTm n) :
      Γ ⊢[PRAAx] le ((K*productBudget)*D)
        (productBudget*unit (GaussianRootSchedule.binaryLength K+v)) := by
    have bl := (GaussianRootSchedule.binary_length_correct (Γ := Γ) K).andE₁
    have e : Γ ⊢[PRAAx] unit (GaussianRootSchedule.binaryLength K+v) ≐
        unit (GaussianRootSchedule.binaryLength K)*D := pw_add _ _ _
    exact le_congr (by ipra_ring) ((by ipra_ring : Γ ⊢[PRAAx]
      (D*productBudget)*unit (GaussianRootSchedule.binaryLength K) ≐
      productBudget*(unit (GaussianRootSchedule.binaryLength K)*D)).eqTrans
      (congrMul (.eqRefl _) e.eqSymm)) (mul_le_mul_left (D*productBudget) bl)
  have h1 : Γ ⊢[PRAAx] distanceBounded (fold (V p) N q (anchor J)) FN productBudget D :=
    distance_symmetric _ _ _ _ d
      (distance_radius_mono _ _ _ _ _ _ (unit_positive vN) d (pay N)
        (retained_root_clock_distance q b N p c vN J hq hb hp (le_add_right p t)))
  have h2 : Γ ⊢[PRAAx] distanceBounded FN FNM R D :=
    distance_symmetric _ _ _ _ d
      (distance_radius_mono_den d hn (retained_cutoff_distance q b N M c J hq hb (le_trans d hn)))
  have ix : Γ ⊢[PRAAx] fold (V c) (M+N) q (anchor J) ≐ FNM :=
    sum_index_congr body (add_comm M N) (.eqRefl _)
  have h3 : Γ ⊢[PRAAx] distanceBounded FNM FM R D :=
    distance_congr ix (.eqRefl _) (.eqRefl _) (.eqRefl _)
      (distance_radius_mono_den d hm (retained_cutoff_distance q b M N c J hq hb (le_trans d hm)))
  have h4 : Γ ⊢[PRAAx] distanceBounded FM (fold (V t) M q (anchor J)) productBudget D :=
    distance_radius_mono _ _ _ _ _ _ (unit_positive vM) d (pay M)
      (retained_root_clock_distance q b M t c vM J hq hb ht (le_add_left t p))
  exact distance_triangle_same _ _ _ _ _ _ d h1
    (distance_triangle_same _ _ _ _ _ _ d h2 (distance_triangle_same _ _ _ _ _ _ d h3 h4))

/-- The literal Taylor schedule pays its own cutoff and root-clock requirements
when compared with any independently sampled exact anchor fold. -/
theorem scheduled_against_fold (q b J k M t v : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hb : Γ ⊢[PRAAx] lt b (count q))
    (hk : Γ ⊢[PRAAx] le (phasePrecisionFloor v) k) (hM : Γ ⊢[PRAAx] le (unit v) M)
    (ht : Γ ⊢[PRAAx] le (phasePrecisionFloor (GaussianRootSchedule.binaryLength M+v)) t) :
    let T := entry (block q) b
    let V := valueTable (sndT T) q (fstT T) t
    let R : PTm n := pw (num 3) (num 8)
    Γ ⊢[PRAAx] distanceBounded (evaluate (scheduledTable (sndT T) q (fstT T) J k) qzero)
      (fold V M q (anchor J)) (productBudget+(R+(R+productBudget))) (unit v) := by
  let T := entry (block q) b
  let s := coefficientPrecisionFor q J k
  let N := cutoff q J s
  let ℓ := GaussianRootSchedule.binaryLength N
  let p := valuePrecision q J s zero
  have hs : Γ ⊢[PRAAx] le (phasePrecisionFloor v) s :=
    le_trans hk (le_trans (le_succ_self k) (le_add_right _ _))
  have hvs : Γ ⊢[PRAAx] le v s := le_trans (le_add_right v (num 526)) hs
  have ep : Γ ⊢[PRAAx] phasePrecisionFloor (ℓ+v) ≐ phasePrecisionFloor v+ℓ := by
    dsimp only [phasePrecisionFloor]
    ipra_ring
  have eb : Γ ⊢[PRAAx] GaussianRootSchedule.binaryLength (N*pw N zero) ≐ ℓ := by
    have e := (congrMul (Prf.eqRefl (Γ := Γ) N) (pw_zero N)).eqTrans (Common.mul_one_right N)
    ipra_congr (GaussianRootSchedule.binaryLength (var 0) : PTm 1) with [e]
  have pp : Γ ⊢[PRAAx] le (phasePrecisionFloor (ℓ+v)) p :=
    le_congr ep.eqSymm (congrAdd (.eqRefl (s+two)) eb.eqSymm)
      (add_le_add_right ℓ (le_trans hs (le_add_right s two)))
  have hN := NonprincipalTaylorCoefficientCauchy.cutoff_dyadic_lower q J s v (Common.one_le_of_pos hq) hvs
  exact distance_congr (scheduled_at_center (sndT T) q (fstT T) J k).eqSymm
    (.eqRefl _) (.eqRefl _) (.eqRefl _) (retained_joint_distance q b N M p t v J hq hb hN hM pp ht)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedTaylorAnchorFold
