import IPRADerivations.AnalyticNumberTheory.GRH.RetainedCharacterCycle
import IPRADerivations.Analysis.Integration.Quadrature.GaussianRationalQuadratureDifference
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.PolynomialFactors.GaussianRationalLinearProduct

/-!
# Mean-zero correction of the scheduled character table

Subtract the exact Gaussian rational cycle mean from every stored
row. The corrected cycle sums to zero in iPRA, and the correction
cost is the original cycle bound divided by the positive modulus.
-/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterMeanZeroTable

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open NonprincipalExponentCoefficient (valueTable valueRow valueTable_entry subst_valueTable)
open RetainedCharacterCycle (cycleSum)
open ComplexLogarithmRemainder (oneCode scale mul normSq_one)
open GaussianCoefficientNormOrder (qsub_self)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric)
open GaussianRationalFiniteSum (sum sum_canonical subst_sum)
open GaussianRationalHorner (ofGaussian ofGaussian_represents qmul qzero canonical canonical_unique
  qmul_represents qmul_canonical represents_congr positive_product)
open GaussianRationalLinearProduct (add_sub_right)
open GaussianRationalMetric (qsub bounded distanceBounded bounded_of_same_denominator subst_bounded)
open GaussianRationalNaturalScale (natScale naturalPoint natScale_as_product natural_point_represents)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalQuadratureDifference (differenceBody difference_body_at finite_sum_difference)
open GaussianRationalReciprocal (qone qone_represents_scaled bound_congr bounded_product bounded_difference_one)
open GaussianRationalRiemannRefinement (constantBody constant_sum termsDistance)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr qone_canonical)
open GaussianReciprocalHorner (qmul_associative qmul_one_right qsub_add_cancel)
open GaussianRootAlgebra (equal equal_of_values re_mul im_mul re_one im_one re_scale im_scale)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rowBody : PTm 2 := entry (var 1) (var 0)

@[simp] theorem row_body_at (i V : PTm n) : inst2 rowBody i V = entry V i := by
  simp [rowBody,inst2]

private def inverseCount (q : PTm n) : PTm n := ofGaussian oneCode q

/-- Divide the actual scheduled finite cycle sum by its modulus. -/
def cycleMean (C q h p : PTm n) : PTm n := qmul (inverseCount q) (cycleSum C q h p)

def correctedRow (C q h p i : PTm n) : PTm n := qsub (valueRow C h p i) (cycleMean C q h p)

def correctedTable (C q h p : PTm n) : PTm n :=
  sequence (differenceBody rowBody constantBody) q (pairT (valueTable C q h p) (cycleMean C q h p))

def correctedCycleSum (C q h p : PTm n) : PTm n := sum rowBody q (correctedTable C q h p)

private theorem subst_cycleSum {m : ℕ} (σ : Fin n → PTm m) (C q h p : PTm n) :
    Syn.subst σ (cycleSum C q h p) =
      cycleSum (Syn.subst σ C) (Syn.subst σ q) (Syn.subst σ h) (Syn.subst σ p) := by
  simp only [cycleSum,subst_sum,subst_valueTable]

ipra_subst cycleMean [inverseCount,ComplexLogarithmRemainder.subst_oneCode,subst_cycleSum]
ipra_subst correctedRow [NonprincipalExponentCoefficient.subst_valueRow]
ipra_subst correctedTable [subst_sequence,subst_valueTable]
ipra_subst correctedCycleSum

theorem correctedTable_length (C q h p : PTm n) :
    Γ ⊢[PRAAx] length (correctedTable C q h p) ≐ q :=
  sequence_length _ _ _

private theorem correctedTable_raw_entry (C q h p i : PTm n) (hi : Γ ⊢[PRAAx] lt i q) :
    Γ ⊢[PRAAx] entry (correctedTable C q h p) i ≐
      qsub (entry (valueTable C q h p) i) (cycleMean C q h p) := by
  refine (sequence_decode (differenceBody rowBody constantBody) hi).eqTrans ?_
  simpa only [row_body_at,GaussianRationalRiemannRefinement.constant_entry] using
    (difference_body_at (Γ := Γ) rowBody constantBody i (valueTable C q h p) (cycleMean C q h p))

theorem correctedTable_entry (C q h p i : PTm n) (hi : Γ ⊢[PRAAx] lt i q) :
    Γ ⊢[PRAAx] entry (correctedTable C q h p) i ≐ correctedRow C q h p i :=
  (correctedTable_raw_entry C q h p i hi).eqTrans
    (qsub_congr (valueTable_entry C q h p i hi) (.eqRefl _))

private theorem inverse_count (q : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] qmul (naturalPoint q) (inverseCount q) ≐ qone := by
  have rep := qmul_represents (naturalPoint q) (inverseCount q) (scale q oneCode) oneCode one q
    (le_refl one) hq (natural_point_represents q) (ofGaussian_represents oneCode q hq)
  have numerator : Γ ⊢[PRAAx] equal (mul (scale q oneCode) oneCode) (scale q oneCode) := by
    apply equal_of_values <;> simp only [re_mul,im_mul,re_scale,im_scale,re_one,im_one] <;> ring
  exact canonical_unique _ _ _ q (qmul_canonical _ _) qone_canonical hq
    (represents_congr (.eqRefl _) numerator (one_mul q) rep) (qone_represents_scaled q)

private theorem cycle_sum_canonical (C q h p : PTm n) : Γ ⊢[PRAAx] canonical (cycleSum C q h p) :=
  sum_canonical rowBody q (valueTable C q h p)

theorem mean_times_count (C q h p : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] natScale q (cycleMean C q h p) ≐ cycleSum C q h p := by
  let S := cycleSum C q h p
  exact (natScale_as_product q (cycleMean C q h p)).eqTrans
    ((qmul_associative (naturalPoint q) (inverseCount q) S).eqSymm.eqTrans
      ((qmul_congr (inverse_count q hq) (.eqRefl S)).eqTrans
        ((qmul_commutative qone S).eqTrans (qmul_one_right S (cycle_sum_canonical C q h p)))))

/-- Summing the actual corrected table entries over one positive cycle gives the canonical zero code. -/
theorem corrected_cycle_zero (C q h p : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] correctedCycleSum C q h p ≐ qzero := by
  let V := valueTable C q h p
  let m := cycleMean C q h p
  let body := differenceBody rowBody constantBody
  have fold : Γ ⊢[PRAAx] correctedCycleSum C q h p ≐ sum body q (pairT V m) := by
    apply GaussianRationalFiniteSum.sum_congr_bounded
    refine .allI (.impI ?_)
    simpa only [correctedTable,body, V,m,Syn.shift,subst_sequence,row_body_at] using
      (sequence_decode body (x := Syn.shift (pairT V m)) Prf.hyp0)
  exact fold.eqTrans ((finite_sum_difference rowBody constantBody q V m).eqTrans
    ((qsub_congr (.eqRefl _) ((constant_sum m q).eqTrans (mean_times_count C q h p hq))).eqTrans
      (qsub_self (cycleSum C q h p))))

private theorem inverses_bounded (q : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] bounded (inverseCount q) one q :=
  bounded_of_same_denominator hq (ofGaussian_represents _ _ hq)
    (le_congr normSq_one.eqSymm (one_mul one).eqSymm (le_refl one))

theorem cycleMean_bounded (C q h p A D : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hD : Γ ⊢[PRAAx] le one D)
    (hcycle : Γ ⊢[PRAAx] bounded (cycleSum C q h p) A D) :
    Γ ⊢[PRAAx] bounded (cycleMean C q h p) A (q*D) :=
  bound_congr (.eqRefl _) (one_mul A) (.eqRefl _)
    (bounded_product _ _ _ _ _ _ hq hD (inverses_bounded q hq) hcycle)

/-- Row correction incurs exactly the cycle tolerance divided by the positive modulus. -/
theorem correctedRow_distance (C q h p i A D : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hD : Γ ⊢[PRAAx] le one D)
    (hcycle : Γ ⊢[PRAAx] bounded (cycleSum C q h p) A D) :
    Γ ⊢[PRAAx] distanceBounded (correctedRow C q h p i) (valueRow C h p i) A (q*D) := by
  let a := valueRow C h p i
  let m := cycleMean C q h p
  have ha : Γ ⊢[PRAAx] canonical a := qmul_canonical _ _
  have hm : Γ ⊢[PRAAx] canonical m := qmul_canonical _ _
  have diff : Γ ⊢[PRAAx] qsub a (qsub a m) ≐ m :=
    (qsub_congr (add_sub_right m a ha).eqSymm (.eqRefl _)).eqTrans
      (qsub_add_cancel m (qsub a m) hm)
  exact distance_symmetric _ _ _ _ (positive_product q D hq hD)
    (bound_congr diff.eqSymm (.eqRefl _) (.eqRefl _) (cycleMean_bounded C q h p A D hq hD hcycle))

/-- A cycle bound with a factor of the modulus pays a row error at the original denominator. -/
theorem correctedTable_entry_distance (C q h p i A D : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hD : Γ ⊢[PRAAx] le one D) (hi : Γ ⊢[PRAAx] lt i q)
    (hcycle : Γ ⊢[PRAAx] bounded (cycleSum C q h p) (q*A) D) :
    Γ ⊢[PRAAx] distanceBounded (entry (correctedTable C q h p) i) (entry (valueTable C q h p) i) A D :=
  distance_congr (correctedTable_entry C q h p i hi).eqSymm (valueTable_entry C q h p i hi).eqSymm
    (.eqRefl _) (.eqRefl _)
    (distance_radius_mono _ _ _ _ _ _ (positive_product q D hq hD) hD
      (le_of_eq_add (d := zero) (by ipra_ring)) (correctedRow_distance C q h p i (q*A) D hq hD hcycle))

/-- A correction budget of at most one enlarges an integer row cap by one. -/
theorem correctedTable_entry_bounded (C q h p i R A D : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hD : Γ ⊢[PRAAx] le one D) (hi : Γ ⊢[PRAAx] lt i q)
    (hA : Γ ⊢[PRAAx] le A D)
    (hrow : Γ ⊢[PRAAx] bounded (entry (valueTable C q h p) i) R one)
    (hcycle : Γ ⊢[PRAAx] bounded (cycleSum C q h p) (q*A) D) :
    Γ ⊢[PRAAx] bounded (entry (correctedTable C q h p) i) (R+one) one := by
  have scale := positive_product q D hq hD
  have budget : Γ ⊢[PRAAx] le ((q*A)*one) (one*(q*D)) :=
    le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left q hA)
  have mean := bounded_radius_mono _ _ _ _ _ scale (le_refl one) budget
    (cycleMean_bounded C q h p (q*A) D hq hD hcycle)
  exact bound_congr (correctedTable_raw_entry C q h p i hi).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_difference_one hrow mean)

theorem corrected_table_terms_distance (C q h p A D : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hD : Γ ⊢[PRAAx] le one D)
    (hcycle : Γ ⊢[PRAAx] bounded (cycleSum C q h p) (q*A) D) :
    Γ ⊢[PRAAx] termsDistance rowBody rowBody q (correctedTable C q h p) (valueTable C q h p) A D := by
  refine .allI (.impI ?_)
  let c := Syn.shift C
  let k := Syn.shift q
  let b := Syn.shift h
  let t := Syn.shift p
  let a := Syn.shift A
  let d := Syn.shift D
  have hc : Γ.map Fm.shift ⊢[PRAAx] bounded (cycleSum c k b t) (k*a) d := by
    simpa only [Fm.shift,Syn.shift,subst_bounded,subst_cycleSum,PTm.subst_mul,c,k,b,t,a,d] using hcycle.shift
  simpa only [Syn.shift,subst_correctedTable,subst_valueTable,row_body_at,c,k,b,t,a,d] using
    correctedTable_entry_distance c k b t (var 0) a d
      (Order.shift_one_le hq).wk (Order.shift_one_le hD).wk Prf.hyp0 hc.wk

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterMeanZeroTable
