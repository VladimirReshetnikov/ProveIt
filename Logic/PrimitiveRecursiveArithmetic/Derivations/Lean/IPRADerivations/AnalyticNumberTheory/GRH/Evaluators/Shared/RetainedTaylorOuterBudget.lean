import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.RetainedCharacterDyadicCycle
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorDegreeBudget

/-!
# Numeric bounds for the retained Taylor outer-disk comparison

The original term-count budget pays the initial retained-cycle clock.
The report magnitude covers the resulting scaled coefficient estimate.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedTaylorOuterBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (le_mul_mono)
open LeanProofs.IPRA.AnalyticNumberTheory.Totatives (pw_two_lt)
open CharacterCyclicRootMultiplication (cyclicProductBudget)
open CharacterRootComplement (complementProductBudget)
open CharacterRootPhaseCutoffs (phasePrecisionFloor productBudget)
open CharacterRootQuarterFactors (separationFactor)
open CharacterRootQuarterProduct (fourthPowerBudget)
open CharacterRootQuarterSeparation (halfTurnDenominator)
open CharacterRootSeparation (separationPrecision separationDenominator)
open CharacterRootWrappedProduct (wrapBudget)
open GaussianFactorBudget (power_positive)
open GaussianRootSchedule (binaryLength binary_length_correct binary_length_minimal)
open GaussianRationalHorner (positive_product)
open QuarticTaylorBudgets
  (anchor_positive coefficientPrecisionFor strictBinaryLength strictBinaryLength_positive termCountFor)
open QuarticTaylorCoefficientProgram (anchor)
open RawExponentTableProgram (totientT)
open RetainedCharacterDyadicCycle (cyclePrecision)
open RetainedTaylorDegreeBudget (blockSize magnitude)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

private def rowRadius : PTm n := pw (num 3) (num 8)
private def radix : PTm n := pw two (num 13)
private def termBudget (q J : PTm n) : PTm n := two*magnitude q J*blockSize J

private theorem row_radius_succ_le : Γ ⊢[PRAAx] le ((rowRadius : PTm n)+one) radix := by
  refine le_of_eq_add (d := num 1630) ?_
  unfold rowRadius radix
  have h₃ : Γ ⊢[PRAAx] pw (num 3) (num 8) ≐ num 6561 := pw_numeral 3 8
  have h₂ : Γ ⊢[PRAAx] pw two (num 13) ≐ num 8192 := pw_numeral 2 13
  ipra_lc natEq h₂-natEq h₃

private theorem radix_positive : Γ ⊢[PRAAx] le one (radix : PTm n) :=
  power_positive two _ Common.one_le_two

private theorem twice_radix_le_anchor (J : PTm n) : Γ ⊢[PRAAx] le (two*radix) (anchor J) := by
  have h₄ : Γ ⊢[PRAAx] le (num 4) (J+num 12) :=
    le_trans (by ipra_le 8) (le_add_left (num 12) J)
  have h₁ : Γ ⊢[PRAAx] pw two (num 4) ≐ pw (num 4) two :=
    (pw_numeral 2 4).eqTrans (pw_numeral 4 2).eqSymm
  have h₂ : Γ ⊢[PRAAx] two*radix ≐ pw two (num 10)*pw two (num 4) := by
    unfold radix
    exact ((mul_comm _ _).eqTrans (pw_succ two (num 13)).eqSymm).eqTrans
      ((congrAp2 powF (by ipra_ring) (.eqRefl two)).eqTrans (pw_add two (num 10) (num 4)))
  exact le_congr (h₂.eqTrans (congrMul (.eqRefl _) h₁)).eqSymm (.eqRefl _)
    (mul_le_mul_left (pw two (num 10)) (pw_le_pw two h₄))

private theorem radix_le_anchor (J : PTm n) : Γ ⊢[PRAAx] le radix (anchor J) :=
  le_trans (le_congr (one_mul _ ) (.eqRefl _) (mul_le_mul_right radix Common.one_le_two))
    (twice_radix_le_anchor J)

private theorem exponent_cancel {a b : PTm n} (h : Γ ⊢[PRAAx] le (pw two a) (pw two b)) :
    Γ ⊢[PRAAx] le a b := by
  refine .orE (lt_or_le b a) ?_ Prf.hyp0
  exact le_lt_absurd _ h.wk (pw_two_lt Prf.hyp0)

private theorem length_le (x b : PTm n) (h : Γ ⊢[PRAAx] le x (pw two b)) :
    Γ ⊢[PRAAx] le (binaryLength x) b := by
  refine .orE (lt_or_le b (binaryLength x)) ?_ Prf.hyp0
  exact .botE _ (.impE (binary_length_minimal x b Prf.hyp0) h.wk)

private theorem strict_length_success (x : PTm n) :
    Γ ⊢[PRAAx] le x (pw two (strictBinaryLength x)) :=
  le_trans (le_trans (Common.le_add_monus x one) (add_le_add_right _ Common.one_le_two))
    (binary_length_correct _).andE₁

/-- The literal coefficient precision leaves the whole observation
stage available after paying the number of live Taylor degrees. -/
theorem term_add_stage_le_precision (q J k : PTm n) :
    Γ ⊢[PRAAx] le (termCountFor q J k+k) (coefficientPrecisionFor q J k) := by
  let N := termCountFor q J k
  let X := succ N*pw (succ (anchor J)) N
  have ha : Γ ⊢[PRAAx] le two (succ (anchor J)) := Order.succ_le_succ (anchor_positive J)
  have hX : Γ ⊢[PRAAx] le (pw two N) X := le_trans (pw_le_pw N ha)
    (le_congr (one_mul _ ) (.eqRefl _) (mul_le_mul_right _ (Common.one_le_succ N)))
  have h := exponent_cancel (le_trans hX (strict_length_success X))
  change Γ ⊢[PRAAx] le (N+k) (succ k+strictBinaryLength X)
  ipra_le sl h + sl (le_succ_self k)

private theorem totient_le (q : PTm n) : Γ ⊢[PRAAx] le (totientT q) q := by
  change Γ ⊢[PRAAx] le (LeanProofs.IPRA.AnalyticNumberTheory.Totient.phi q) q
  refine le_congr (.eqRefl _) (Common.mul_one_right q)
    (sum_le_uniform_bound (L := one) LeanProofs.IPRA.AnalyticNumberTheory.Totient.totBody (.allI (.impI ?_)))
  rw [LeanProofs.IPRA.AnalyticNumberTheory.Totient.inst2_tot, show Syn.shift (one : PTm n) = one by simp [Syn.shift]]
  exact Common.eqb_le_one _ _

private theorem product_budget_bound : Γ ⊢[PRAAx] le (productBudget : PTm n) (num 4*radix) := by
  have hm := row_radius_succ_le (Γ := Γ)
  change Γ ⊢[PRAAx] le (two*rowRadius+two) (num 4*radix)
  ipra_le 2*sl hm+2*𝔞(radix)

private theorem row_triple_bound : Γ ⊢[PRAAx] le (num 3+rowRadius : PTm n) (num 4*radix) := by
  have hm := row_radius_succ_le (Γ := Γ)
  ipra_le sl hm+2*sl (radix_positive (Γ := Γ))+𝔞(radix)

private theorem fourth_budget_bound :
    Γ ⊢[PRAAx] le (fourthPowerBudget : PTm n) (num 12*radix*radix*radix) := by
  let B : PTm n := radix
  let M : PTm n := rowRadius
  have hM : Γ ⊢[PRAAx] le M B := le_trans (le_add_right M one) row_radius_succ_le
  have hB : Γ ⊢[PRAAx] le one B := radix_positive
  have square := le_mul_mono hM hM
  have lm : Γ ⊢[PRAAx] le M (B*B) := le_trans hM
    (le_congr (one_mul B) (.eqRefl _) (mul_le_mul_right B hB))
  have lone : Γ ⊢[PRAAx] le one (B*B) := positive_product _ _ hB hB
  have total : Γ ⊢[PRAAx] le (M*M+M+one) (num 3*B*B) :=
    le_congr (.eqRefl _) (by ipra_ring) (add_le_add₂ (add_le_add₂ square lm) lone)
  exact le_congr (.eqRefl _) (by ipra_ring) (le_mul_mono product_budget_bound total)

private theorem complement_budget_bound :
    Γ ⊢[PRAAx] le (complementProductBudget : PTm n) (num 8*radix) :=
  le_congr (.eqRefl _) (by ipra_ring) (add_le_add₂ product_budget_bound row_triple_bound)

private theorem row_le_cube : Γ ⊢[PRAAx] le (radix : PTm n) (radix*radix*radix) := by
  exact le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right radix
    (positive_product _ _ radix_positive radix_positive))

private def clockCap (h : PTm n) : PTm n := (num 32*radix*radix*radix)*halfTurnDenominator h

private theorem separation_argument_bound (h : PTm n) :
    Γ ⊢[PRAAx] le ((fourthPowerBudget+two*complementProductBudget)*halfTurnDenominator h) (clockCap h) := by
  have comp : Γ ⊢[PRAAx] le (complementProductBudget : PTm n) (num 8*(radix*radix*radix)) :=
    le_trans complement_budget_bound (mul_le_mul_left (num 8) row_le_cube)
  have bound : Γ ⊢[PRAAx] le (fourthPowerBudget+two*complementProductBudget : PTm n)
      (num 32*radix*radix*radix) := by
    ipra_le sl (fourth_budget_bound (Γ := Γ))+2*sl comp+4*𝔞(radix)*𝔞(radix)*𝔞(radix)
  exact mul_le_mul_right (halfTurnDenominator h) bound

private theorem cyclic_budget_bound : Γ ⊢[PRAAx] le (cyclicProductBudget : PTm n) (num 16*radix*radix) := by
  let B : PTm n := radix
  let M : PTm n := rowRadius
  have hM : Γ ⊢[PRAAx] le M B := le_trans (le_add_right M one) row_radius_succ_le
  have hb : Γ ⊢[PRAAx] le B (B*B) :=
    le_congr (one_mul B) (.eqRefl _) (mul_le_mul_right B radix_positive)
  have prod : Γ ⊢[PRAAx] le (M*(num 3+M)) (B*(num 4*B)) := le_mul_mono hM row_triple_bound
  have cost : Γ ⊢[PRAAx] le (productBudget : PTm n) (num 4*(B*B)) :=
    le_trans product_budget_bound (mul_le_mul_left (num 4) hb)
  unfold cyclicProductBudget wrapBudget
  change Γ ⊢[PRAAx] le (productBudget+productBudget+M*(num 3+M)) (num 16*B*B)
  ipra_le 2*sl cost+sl prod+4*𝔞 B*𝔞 B

private theorem cycle_argument_bound (q h : PTm n) :
    Γ ⊢[PRAAx] le (q*cyclicProductBudget*separationDenominator h) (q*clockCap h) := by
  have hM : Γ ⊢[PRAAx] le rowRadius radix := le_trans (le_add_right _ _) row_radius_succ_le
  have hS := mul_le_mul_left (two*halfTurnDenominator h) hM
  exact le_congr (.eqRefl _) (by unfold clockCap; ipra_ring)
    (le_mul_mono (mul_le_mul_left q cyclic_budget_bound) hS)

private theorem clock_cap_le_term_budget (q J : PTm n) {h : PTm n}
    (hh : Γ ⊢[PRAAx] le h q) : Γ ⊢[PRAAx] le (clockCap h) (termBudget q J) := by
  let A := anchor J
  let α : PTm n := two*radix
  have ha : Γ ⊢[PRAAx] le α A := twice_radix_le_anchor J
  have hsq := le_mul_mono (le_trans ha (le_succ_self A)) (le_trans ha (le_succ_self A))
  have h₁ : Γ ⊢[PRAAx] pw two (num 11) ≐ num 2048 := pw_numeral 2 11
  have h₂ : Γ ⊢[PRAAx] pw two (num 7) ≐ num 128 := pw_numeral 2 7
  have h₃ := Common.pw_two (Γ := Γ) (succ A)
  have eq : Γ ⊢[PRAAx] termBudget q J ≐ two*(num 2048*succ q*(succ A*succ A))*(num 128*A) :=
    congrMul (congrMul (.eqRefl _) (congrMul (congrMul h₁ (.eqRefl _)) h₃)) (congrMul h₂ (.eqRefl _))
  have mono := le_mul_mono (mul_le_mul_left two
    (le_mul_mono (mul_le_mul_left (num 2048) (le_trans hh (le_succ_self q))) hsq))
    (mul_le_mul_left (num 128) ha)
  exact le_congr (by unfold clockCap halfTurnDenominator separationFactor; dsimp only [α]; ipra_ring)
    eq.eqSymm mono

private theorem modulus_le_term_budget (q J : PTm n) : Γ ⊢[PRAAx] le q (termBudget q J) := by
  let A := anchor J
  have hA := anchor_positive (Γ := Γ) J
  have h₁ := power_positive (Γ := Γ) two (num 11) Common.one_le_two
  have h₂ := power_positive (Γ := Γ) (succ A) two (Common.one_le_succ A)
  have h₃ := positive_product _ _
    (power_positive (Γ := Γ) two (num 7) Common.one_le_two) hA
  have hm : Γ ⊢[PRAAx] le q (magnitude q J) :=
    le_congr (by ipra_ring) (.eqRefl _)
      (le_mul_mono (le_mul_mono h₁ (le_succ_self q)) h₂)
  exact le_congr (by ipra_ring) (.eqRefl _)
    (le_mul_mono (le_mul_mono Common.one_le_two hm) h₃)

/-- The fixed cycle overhead fits in the literal count of Taylor terms. -/
theorem cycle_floor_le_term_count (q J k : PTm n) :
    Γ ⊢[PRAAx] le (phasePrecisionFloor (cyclePrecision q zero)) (termCountFor q J k) := by
  let X := termBudget q J
  let b := strictBinaryLength X
  let h := totientT q
  let s := (fourthPowerBudget+two*complementProductBudget)*halfTurnDenominator h
  let c := q*cyclicProductBudget*separationDenominator h
  have hX : Γ ⊢[PRAAx] le X (pw two b) := strict_length_success X
  have cap := clock_cap_le_term_budget (Γ := Γ) q J (totient_le q)
  have sclock : Γ ⊢[PRAAx] le (binaryLength s) b :=
    length_le s b (le_trans (separation_argument_bound h) (le_trans cap hX))
  have cyc : Γ ⊢[PRAAx] le c (X*X) :=
    le_trans (cycle_argument_bound q h) (le_mul_mono (modulus_le_term_budget q J) cap)
  have cclock : Γ ⊢[PRAAx] le (binaryLength c) (b+b) :=
    length_le c (b+b) (le_trans cyc
      (le_congr (.eqRefl _) (pw_add two b b).eqSymm (le_mul_mono hX hX)))
  have hb : Γ ⊢[PRAAx] le one b := strictBinaryLength_positive X
  have clock : Γ ⊢[PRAAx] le (phasePrecisionFloor (cyclePrecision q zero)) (num 529*b) := by
    change Γ ⊢[PRAAx] le (binaryLength s+binaryLength c+zero+num 526) (num 529*b)
    ipra_le sl sclock+sl cclock+526*sl hb
  have block : Γ ⊢[PRAAx] le (num 529) (blockSize J) := by
    have h₁ : Γ ⊢[PRAAx] le (num 529) radix := by
      have hval : Γ ⊢[PRAAx] pw two (num 13) ≐ num 8192 := pw_numeral 2 13
      refine le_congr (.eqRefl _) hval.eqSymm (le_of_eq_add (d := num 7663) ?_)
      ipra_ring
    exact le_trans (le_trans h₁ (radix_le_anchor J))
      (le_congr (one_mul _) (.eqRefl _)
        (mul_le_mul_right (anchor J) (power_positive two _ Common.one_le_two)))
  exact le_trans clock (le_mul_mono block (le_add_left b k))

/-- A single literal report coefficient precision pays the initial
retained-cycle precision for every report degree. -/
theorem cycle_floor_le_coefficient_precision (q J k : PTm n) :
    Γ ⊢[PRAAx] le (phasePrecisionFloor (cyclePrecision q zero)) (coefficientPrecisionFor q J k) :=
  le_trans (cycle_floor_le_term_count q J k)
    (le_trans (le_add_right _ k) (term_add_stage_le_precision q J k))

/-- The precision from two report stages also pays the same cycle clock. -/
theorem cycle_floor_le_common_precision (q J k l : PTm n) :
    Γ ⊢[PRAAx] le (phasePrecisionFloor (cyclePrecision q zero))
      (coefficientPrecisionFor q J k+coefficientPrecisionFor q J l) :=
  le_trans (cycle_floor_le_coefficient_precision q J k) (le_add_right _ _)

/-- The report magnitude covers the corrected outer coefficient
bound and the extra unit used to pay the raw mean. -/
theorem corrected_outer_cap_le_magnitude (q J : PTm n) :
    Γ ⊢[PRAAx] le (two*(q*(pw (num 3) (num 8)+one))*(num 514*anchor J)+one) (magnitude q J) := by
  let A := anchor J
  let U : PTm n := pw two (num 11)
  have hU := power_positive (Γ := Γ) two (num 11) Common.one_le_two
  have hA := anchor_positive (Γ := Γ) J
  have hRow : Γ ⊢[PRAAx] le (rowRadius+one) A := le_trans row_radius_succ_le (radix_le_anchor J)
  have hConst : Γ ⊢[PRAAx] le (two*num 514) U := by
    have e : Γ ⊢[PRAAx] U ≐ num 2048 := pw_numeral 2 11
    exact le_congr (.eqRefl _) e.eqSymm (le_of_eq_add (d := num 1020) (by ipra_ring))
  have first : Γ ⊢[PRAAx] le (two*(q*(rowRadius+one))*(num 514*A)) ((U*q)*(A*A)) :=
    le_congr (by ipra_ring) (by ipra_ring)
      (le_mul_mono hConst (mul_le_mul_left q (mul_le_mul_right A hRow)))
  have hone : Γ ⊢[PRAAx] le one (U*(A*A)) := positive_product _ _ hU (positive_product _ _ hA hA)
  have second : Γ ⊢[PRAAx] le ((U*q)*(A*A)+one) ((U*succ q)*(A*A)) :=
    le_congr (.eqRefl _) (by ipra_ring) (add_le_add₂ (le_refl _) hone)
  have last : Γ ⊢[PRAAx] le ((U*succ q)*(A*A)) (magnitude q J) :=
    le_congr (congrMul (.eqRefl _) (Common.pw_two A)) (.eqRefl _)
      (mul_le_mul_left _ (pw_le_pw two (le_succ_self A)))
  exact le_trans (add_le_add_right one first) (le_trans second last)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedTaylorOuterBudget
