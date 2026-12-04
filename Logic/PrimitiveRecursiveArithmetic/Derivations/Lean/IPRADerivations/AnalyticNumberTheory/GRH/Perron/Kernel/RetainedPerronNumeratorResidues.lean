import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Kernel.RetainedPerronNumeratorAtInteger

/-! The residues of the common Perron numerator at the two physical poles. -/

set_option autoImplicit false
set_option maxHeartbeats 360000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronNumeratorResidues

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (oneCode scale)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radius_congr)
open GaussianMeshLogSign (inverse_point_product)
open GaussianFactorBudget (power_positive)
open GaussianFastValueCut (distance_difference_same)
open GaussianInverseBinomialRows (negative_congr)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (canonical evaluate ofGaussian_canonical qmul qzero)
open GaussianRationalMatrixFiniteSums (negative_as_minusOne)
open GaussianRationalMetric (distanceBounded qnegative qsub)
open GaussianRationalNaturalScale (naturalPoint natural_point_mul natural_point_one natural_point_zero)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right qone)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GaussianRationalPowerAlgebra (qmul_commutative)
open RawCharacterNamedAnchorExponential (inversePower)
open RetainedKernelNumeratorPolynomial (mesh degreeCount)
open RetainedPerronNumeratorAtInteger (numerator_at_nonpositive_integer)
open RetainedPerronNumeratorPolynomial (numeratorBuffer)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem evaluate_shift {z x : PTm n} (C : PTm n) (e : Γ ⊢[PRAAx] z ≐ x) :
    Γ ⊢[PRAAx] evaluate C z ≐ evaluate C x := by
  ipra_congr (evaluate (var 0) (var 1) : PTm 2) with [.eqRefl C,e]

private theorem cancel_cutoff_power (B a K : PTm n) (hK : Γ ⊢[PRAAx] le one K)
    (eq : Γ ⊢[PRAAx] pw B a ≐ K) :
    Γ ⊢[PRAAx] qmul (naturalPoint K) (inversePower a B) ≐ qone := by
  have read : Γ ⊢[PRAAx] inversePower a B ≐ GaussianMeshLogSign.inversePoint K :=
    radius_congr (.eqRefl one) eq
  exact (qmul_commutative (naturalPoint K) (inversePower a B)).eqTrans
    ((qmul_congr read (.eqRefl (naturalPoint K))).eqTrans (inverse_point_product K hK))

/-- The coefficient of the pole at zero approaches the actual cutoff B. -/
theorem numerator_at_zero (p B N G V : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hN : Γ ⊢[PRAAx] le one N)
    (hBG : Γ ⊢[PRAAx] le B (unit G)) (hNG : Γ ⊢[PRAAx] le N (unit G))
    (hV : Γ ⊢[PRAAx] le two V) :
    let C := numeratorBuffer (mesh p G V) (degreeCount p G V) B N
    Γ ⊢[PRAAx] distanceBounded (evaluate C qzero) (naturalPoint B) (num 24*pw B (num 3)) (unit p) := by
  intro C
  let E := pw B (num 3)
  let F := pw B two
  let b := qmul (naturalPoint E) (inversePower (two+zero) B)
  have hF : Γ ⊢[PRAAx] le one F := power_positive B two hB
  have hz : Γ ⊢[PRAAx] qnegative (naturalPoint zero) ≐ qzero :=
    (negative_congr natural_point_zero).eqTrans
      ((negative_as_minusOne qzero).eqTrans (qmul_zero_right _))
  have Eeq : Γ ⊢[PRAAx] E ≐ B*F :=
    (pw_succ B two).eqTrans (mul_comm F B)
  have powered : Γ ⊢[PRAAx] naturalPoint E ≐ qmul (naturalPoint B) (naturalPoint F) := by
    refine (show Γ ⊢[PRAAx] naturalPoint E ≐ naturalPoint (B*F) from ?_).eqTrans
      (natural_point_mul B F).eqSymm
    ipra_congr (naturalPoint (var 0) : PTm 1) with [Eeq]
  have canceled := cancel_cutoff_power B (two+zero) F hF
    (congrAp2 LeanProofs.IPRA.powF (add_zero two) (.eqRefl B))
  have cb : Γ ⊢[PRAAx] canonical (naturalPoint B) :=
    ofGaussian_canonical (scale B oneCode) one (le_refl one)
  have back : Γ ⊢[PRAAx] b ≐ naturalPoint B :=
    (qmul_congr powered (.eqRefl (inversePower (two+zero) B))).eqTrans
      ((qmul_associative (naturalPoint B) (naturalPoint F) (inversePower (two+zero) B)).eqTrans
        ((qmul_congr (.eqRefl (naturalPoint B)) canceled).eqTrans (qmul_one_right _ cb)))
  have unit : Γ ⊢[PRAAx] naturalPoint (pw N zero) ≐ qone := by
    have e : Γ ⊢[PRAAx] naturalPoint (pw N zero) ≐ naturalPoint one := by
      ipra_congr (naturalPoint (var 0) : PTm 1) with [pw_zero N]
    exact e.eqTrans natural_point_one
  have eq : Γ ⊢[PRAAx] qmul b (naturalPoint (pw N zero)) ≐ naturalPoint B :=
    (qmul_congr back unit).eqTrans (qmul_one_right _ cb)
  have hDisk : Γ ⊢[PRAAx] le (zero+two) V := le_congr (by ipra_ring) (.eqRefl V) hV
  have near := numerator_at_nonpositive_integer p B N zero G V hB hN hBG hNG hDisk
  have cost : Γ ⊢[PRAAx] (num 4*E)*(pw N zero+num 4)+E*num 4 ≐ num 24*E :=
    (congrAdd (congrMul (.eqRefl (num 4*E)) (congrAdd (pw_zero N) (.eqRefl (num 4)))) (.eqRefl (E*num 4))).eqTrans
      (by ipra_ring)
  exact distance_congr (evaluate_shift C hz) eq
    cost (.eqRefl _) near

/-- The numerator at the pole at minus one approaches the Euler index N. -/
theorem numerator_at_minus_one (p B N G V : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hN : Γ ⊢[PRAAx] le one N)
    (hBG : Γ ⊢[PRAAx] le B (unit G)) (hNG : Γ ⊢[PRAAx] le N (unit G))
    (hV : Γ ⊢[PRAAx] le (num 3) V) :
    let C := numeratorBuffer (mesh p G V) (degreeCount p G V) B N
    Γ ⊢[PRAAx] distanceBounded (evaluate C (qnegative qone)) (naturalPoint N)
      ((num 4*pw B (num 3))*(N+num 5)) (unit p) := by
  intro C
  let E := pw B (num 3)
  let b := qmul (naturalPoint E) (inversePower (two+one) B)
  have hE : Γ ⊢[PRAAx] le one E := power_positive B (num 3) hB
  have expEq : Γ ⊢[PRAAx] two+one ≐ num 3 := by ipra_ring
  have back : Γ ⊢[PRAAx] b ≐ qone :=
    cancel_cutoff_power B (two+one) E hE (congrAp2 LeanProofs.IPRA.powF expEq (.eqRefl B))
  have Nread : Γ ⊢[PRAAx] naturalPoint (pw N one) ≐ naturalPoint N := by
    ipra_congr (naturalPoint (var 0) : PTm 1) with [pw_one N]
  have cN : Γ ⊢[PRAAx] canonical (naturalPoint N) :=
    ofGaussian_canonical (scale N oneCode) one (le_refl one)
  have eq : Γ ⊢[PRAAx] qmul b (naturalPoint (pw N one)) ≐ naturalPoint N :=
    (qmul_congr back Nread).eqTrans ((qmul_commutative qone (naturalPoint N)).eqTrans (qmul_one_right _ cN))
  have hDisk : Γ ⊢[PRAAx] le (one+two) V := le_congr (by ipra_ring) (.eqRefl V) hV
  have near := numerator_at_nonpositive_integer p B N one G V hB hN hBG hNG hDisk
  have cost : Γ ⊢[PRAAx] (num 4*E)*(pw N one+num 4)+E*num 4 ≐ (num 4*E)*(N+num 5) :=
    (congrAdd (congrMul (.eqRefl (num 4*E)) (congrAdd (pw_one N) (.eqRefl (num 4)))) (.eqRefl (E*num 4))).eqTrans
      (by ipra_ring)
  exact distance_congr (evaluate_shift C (negative_congr natural_point_one)) eq
    cost (.eqRefl _) near

/-- The signed residue sum on the interior closure approaches B−N. -/
theorem numerator_residue_difference (p B N G V : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hN : Γ ⊢[PRAAx] le one N)
    (hBG : Γ ⊢[PRAAx] le B (unit G)) (hNG : Γ ⊢[PRAAx] le N (unit G))
    (hV : Γ ⊢[PRAAx] le (num 3) V) :
    let C := numeratorBuffer (mesh p G V) (degreeCount p G V) B N
    Γ ⊢[PRAAx] distanceBounded (qsub (evaluate C qzero) (evaluate C (qnegative qone)))
      (qsub (naturalPoint B) (naturalPoint N)) ((num 4*pw B (num 3))*(N+num 11)) (unit p) := by
  intro C
  have zeroNear := numerator_at_zero p B N G V hB hN hBG hNG (le_trans (le_succ_self two) hV)
  have minusOneNear := numerator_at_minus_one p B N G V hB hN hBG hNG hV
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_difference_same (evaluate C qzero) (evaluate C (qnegative qone)) (naturalPoint B) (naturalPoint N)
      _ _ _ (unit_positive p) zeroNear minusOneNear)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronNumeratorResidues
