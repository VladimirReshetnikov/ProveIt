import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevelTaylorPrimeVertex
import IPRADerivations.AnalyticNumberTheory.GRH.GeneratedVertexNormSamples

/-!
# The prime-step error for the stored Taylor values

The exact named identity also gives a dyadic error for the actual
retained entries of the two original scheduled arrays. The two array
stages may differ and the factor uses its own requested precision.
-/

set_option autoImplicit false
set_option maxHeartbeats 170000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelScheduledPrimeError

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq')
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianNameEquivalence (point_at_later cross_diagonal_at)
open GaussianNameArithmetic (multiplyModulus multiply_at product_distance)
open GaussianFastValueCut (exponent)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalHorner (qmul qmul_canonical positive_product)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same)
open GeneratedExponentTables (count)
open GeneratedVertexNormSamples (values values_succ)
open ChangedLevelExponentPacket (changedIndex)
open ChangedLevelExponentPacketValidity (changedIndex_live)
open ChangedLevelTaylorPrimeVertex
  (taylorF factorF data factorData productF productData prime_step_at_vertex taylor_source_at_vertex)
open QuadraticRightBoxGrid (centeredVertex)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cost (q ordinal J S H i j : PTm n) : PTm n :=
  num 3+num 3*ChangedLevelEulerFactorName.radius+two*GaussianNameBounds.U taylorF (data q ordinal J S H i j)

/-- Compare the actual stored induced slot against the source slot times
the regular local correction, entirely within the object theory. -/
theorem stored_prime_error (r q ordinal d J K k l S H i j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q)) (hd : Γ ⊢[PRAAx] prime d)
    (hS : Γ ⊢[PRAAx] le one S) (hl : Γ ⊢[PRAAx] le S (num 32*i))
    (hr : Γ ⊢[PRAAx] le i (num 4*S)) (hj : Γ ⊢[PRAAx] le j (two*(S*H)))
    (hJ : Γ ⊢[PRAAx] le H (J+num 8)) (hK : Γ ⊢[PRAAx] le H (K+num 8))
    (hk : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock r) k)
    (hlater : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock r) l) :
    Γ ⊢[PRAAx] distanceBounded
      (entry (values (q*d) K l (centeredVertex K S H i j)) (succ (changedIndex q (q*d) ordinal)))
      (qmul (entry (values q J k (centeredVertex J S H i j)) (succ ordinal))
        (ap2 factorF r (factorData q ordinal d S H i j)))
      (cost q ordinal J S H i j) (unit r) := by
  let Q := q*d
  let a := changedIndex q Q ordinal
  let z := centeredVertex J S H i j
  let w := centeredVertex K S H i j
  let x := data q ordinal J S H i j
  let y := data Q a K S H i j
  let f := factorData q ordinal d S H i j
  let u := exponent (multiplyModulus taylorF factorF x f) r
  let v := productData q ordinal d J S H i j
  let A := entry (values q J k z) (succ ordinal)
  let B := entry (values Q K l w) (succ a)
  let U := GaussianNameBounds.U taylorF x
  let R : PTm n := ChangedLevelEulerFactorName.radius
  have hD : Γ ⊢[PRAAx] le one (unit r) := unit_positive r
  have hd₁ := Common.one_le_of_pos (prime_eq_succ_pred hd)
  have hQ := positive_product q d hq hd₁
  have hdiv : Γ ⊢[PRAAx] dvd q Q := dvd_of_eq' (Common.pos_of_one_le hq) (.eqRefl Q)
  have ha := (changedIndex_live (Common.pos_of_one_le hq) (Common.pos_of_one_le hQ) hdiv ho).andE₁
  have hx := taylor_source_at_vertex q ordinal J S H i j hq ho hS hl hr hj hJ
  have hy := taylor_source_at_vertex Q a K S H i j hQ ha hS hl hr hj hK
  have hf : Γ ⊢[PRAAx] ChangedLevelEulerFactorName.source q ordinal d S S :=
    .andI hq (.andI ho (.andI hd₁ (.andI hS hS)))
  have cx := RetainedTaylorEvaluationName.name_pointCN q ordinal J z hx
  have cf := ChangedLevelEulerFactorName.name_pointCN q ordinal d i S j (S*H) S hf
  have xBound : Γ ⊢[PRAAx] GaussianRationalMetric.bounded (ap2 taylorF u x) U one :=
    GaussianNameBounds.sample_bound taylorF x u cx
  have fBound : Γ ⊢[PRAAx] GaussianRationalMetric.bounded (ap2 factorF r f) R one :=
    ChangedLevelEulerFactorName.name_bound r q ordinal d i S j (S*H) S hf
  have ex : Γ ⊢[PRAAx] A ≐ RetainedTaylorEvaluationName.scheduled q ordinal J k z :=
    values_succ q J k z ordinal ho
  have ey : Γ ⊢[PRAAx] B ≐ RetainedTaylorEvaluationName.scheduled Q a K l w :=
    values_succ Q K l w a ha
  have srcNear : Γ ⊢[PRAAx] distanceBounded A (ap2 taylorF r x) one (unit r) := distance_congr ex.eqSymm (RetainedTaylorEvaluationName.sample_at r q ordinal J z).eqSymm
    (.eqRefl _) (.eqRefl _) (RetainedTaylorEvaluationName.later_observation r k q ordinal J z hx hk)
  have dstNear : Γ ⊢[PRAAx] distanceBounded B (ap2 taylorF r y) one (unit r) := distance_congr ey.eqSymm (RetainedTaylorEvaluationName.sample_at r Q a K w).eqSymm
    (.eqRefl _) (.eqRefl _) (RetainedTaylorEvaluationName.later_observation r l Q a K w hy hlater)
  have hu : Γ ⊢[PRAAx] le r u := le_add_right _ _
  have laterX := point_at_later taylorF x r u cx hu
  have laterF := point_at_later factorF f r u cf hu
  have srcShift : Γ ⊢[PRAAx] distanceBounded A (ap2 taylorF u x) (num 3) (unit r) :=
    distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
      (distance_triangle_same _ _ _ _ _ _ hD srcNear (distance_symmetric _ _ _ _ hD laterX))
  have prod := product_distance A (ap2 taylorF u x) (ap2 factorF r f) (ap2 factorF u f) (num 3) two (unit r) R U hD
    srcShift (distance_symmetric _ _ _ _ hD laterF) fBound xBound
  have sampleProduct : Γ ⊢[PRAAx] ap2 productF r v ≐ qmul (ap2 taylorF u x) (ap2 factorF u f) :=
    (multiply_at taylorF factorF x f r).eqTrans (GaussianExponentialReference.recode_fixed _ (qmul_canonical _ _))
  have exactPrime := cross_diagonal_at r (prime_step_at_vertex q ordinal d J K S H i j hq ho hd hS hl hr hj hJ hK)
  have compare := distance_triangle_same _ _ _ _ _ _ hD
    (distance_triangle_same _ _ _ _ _ _ hD dstNear exactPrime)
    (distance_congr sampleProduct.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
      (distance_symmetric _ _ _ _ hD prod))
  exact distance_congr (.eqRefl _) (.eqRefl _) (by unfold cost; ipra_ring) (.eqRefl _) compare

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelScheduledPrimeError
