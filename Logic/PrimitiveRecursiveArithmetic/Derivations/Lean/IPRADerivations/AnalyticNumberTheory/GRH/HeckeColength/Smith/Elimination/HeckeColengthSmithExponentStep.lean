import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthSmithProductFactor
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthSmithEliminationDeterminant

/-! Each actual paid Smith update keeps its accumulated exponent
within the original budget and its product divisible by that power. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithExponentStep

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage (primeCode)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (power_positive)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthMonicWordLift (prescribedMonicWord)
open HeckeColengthNormalizedColumn (divisibleSourceColumn divisibleResidueRow normalizedResidueRow)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthPivotMatrix (unitVector)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_fields)
open HeckeColengthResidueAlgebra (productVector)
open HeckeColengthResidueDeterminant (residueDeterminant)
open HeckeColengthResidueMinorSign (residueSignBit)
open HeckeColengthResidueOrderedMinor (orderedResidueMinor)
open HeckeColengthResidueSums (scalarVector)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open HeckeColengthResidueZeroFold (product_vector_zero)
open HeckeColengthSmithAccumulatedDet (monic_smith_advance_preserves_determinant)
open HeckeColengthSmithClearing (smithCrossClear)
open HeckeColengthSmithElimination (smithAdvance smithStateField smith_state_field_at)
open HeckeColengthSmithEliminationDeterminant (smithStateDeterminant smithDeterminantPaid)
open HeckeColengthSmithMatrixMinimum (smithMatrixCells smithMatrixMinimum smith_matrix_minimum_position)
open HeckeColengthSmithNextMinimum (reduced_matrix_cell smith_matrix_minimum_divisible_cell)
open HeckeColengthSmithPaidPivot (monic_paid_budget_coordinate monic_paid_smith_pivot_strict)
open HeckeColengthSmithProductFactor (monic_signed_product_of_factored_rows scalar_vector_divisible_residue
  scalar_vector_zero_of_modulus_factor)
open HeckeColengthSmithRemainder (divisible_row_congr)
open HeckeColengthSourceMinimum (minimumValuationPosition)
open TerminalJetResidueProducts (zero_coordinates_at zero_coordinates_congr)

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private theorem scalar_power_congr (Q d p Z : PTm k) {a b : PTm k} (eq : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] scalarVector Q d (pw p a) Z ≐ scalarVector Q d (pw p b) Z := by
  ipra_congr (scalarVector (var 0) (var 1) (pw (var 2) (var 3)) (var 4) : PTm 5)
    with [.eqRefl Q, .eqRefl d, .eqRefl p, eq, .eqRefl Z]

/-- A paid determinant product cannot contain a strict over-budget
factor of the primary prime. -/
theorem monic_paid_scalar_factor_le (p D S H e V Z L W : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D) :
    let q := pw p (succ H)
    let C := monicProductWord q D (prescribedMonicWord p (succ H) D)
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let d := width P
    let T := productTable P C
    (Γ ⊢[PRAAx] V ≐ scalarVector Q d (pw p e) Z) →
    (Γ ⊢[PRAAx] smithDeterminantPaid P C p H (productVector Q T d V L) W) →
    (Γ ⊢[PRAAx] le e H) := by
  intro q C P Q d T scale paid
  have hp := le_trans le_one_two (prime_of_test hpc).andE₁
  have fields := raw_packet_tensor_unit_fields (Γ := Γ) q D C S
  have hQ : Γ ⊢[PRAAx] le one Q := le_congr (.eqRefl one) fields.andE₁.eqSymm (power_positive p (succ H) hp)
  have dPos : Γ ⊢[PRAAx] le one d := le_congr (.eqRefl one) fields.andE₂.andE₁.eqSymm hD
  refine .orE (lt_or_le H e) ?_ Prf.hyp0
  let Δ := lt H e :: Γ
  let a := pw p e
  let b := pw p (monus e (succ H))
  have split : Δ ⊢[PRAAx] e ≐ succ H + monus e (succ H) := eq_add_of_le Prf.hyp0
  have multiple : Δ ⊢[PRAAx] a ≐ Q*b :=
    ((congrAp2 powF split (.eqRefl p)).eqTrans (pw_add _ _ _)).eqTrans
      (congrMul fields.andE₁.eqSymm.wk (.eqRefl b))
  have scaledZero := scalar_vector_zero_of_modulus_factor Q d a b Z hQ.wk multiple
  have leftZero := zero_coordinates_congr d scale.eqSymm.wk scaledZero
  have internal := product_vector_zero Q T d V L (.orI₁ leftZero)
  let product := productVector Q T d (productVector Q T d V L) W
  have both := product_vector_zero Q T d (productVector Q T d V L) W (.orI₁ internal)
  have atZero := zero_coordinates_at product d zero both (show Δ ⊢[PRAAx] lt zero d from dPos.wk)
  have value : Δ ⊢[PRAAx] entry product zero ≐ pw p H :=
    (entry_congr paid.wk (.eqRefl zero)).eqTrans (monic_paid_budget_coordinate p D S H hpc.wk hD.wk)
  have positive : Δ ⊢[PRAAx] lt zero (pw p H) := power_positive p H hp.wk
  exact .botE _ ((Common.ne_of_lt positive).impE (atZero.eqSymm.eqTrans value))

/-- The literal step preserves the prime-power divisibility certificate
of the running product and bounds its exact new exponent register. -/
theorem monic_smith_paid_advance_exponent (p D S U A m H e V W : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D)) :
    let n := succ m
    let q := pw p (succ H)
    let F := prescribedMonicWord p (succ H) D
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let d := width P
    let T := productTable P C
    let next := smithAdvance P C p (succ H) A m e V
    (Γ ⊢[PRAAx] divisibleSourceColumn Q d one (smithMatrixCells A n) (n*n)) →
    (Γ ⊢[PRAAx] divisibleResidueRow Q d (pw p e) V) →
    (Γ ⊢[PRAAx] smithDeterminantPaid P C p H (productVector Q T d V (residueDeterminant Q T d U A n)) W) →
    (Γ ⊢[PRAAx] le (smithStateField next 2) H ⋏
      divisibleResidueRow Q d (pw p (smithStateField next 2)) (smithStateField next 3)) := by
  intro n q F C P Q d T next canonical previous paid
  let Z := smithMatrixCells A n
  let min := smithMatrixMinimum p (succ H) d A n
  let s := minimumValuationPosition p (succ H) d Z (n*n)
  let a := quo s d
  let r := quo a n
  let c := rem a n
  let X := smithCrossClear P C A r c n
  let R := orderedResidueMinor X m r c
  let Y := cell A r c
  let sign := residueSignBit Q (par (r+c))
  let product := productVector Q T d V (scalarVector Q d sign Y)
  let factor := scalarVector Q d sign
    (productVector Q T d (normalizedResidueRow (pw p e) d V) (normalizedResidueRow (pw p min) d Y))
  let total := e+min
  have hp := le_trans le_one_two (prime_of_test hpc).andE₁
  have hq := power_positive p (succ H) hp
  have fields := raw_packet_tensor_unit_fields (Γ := Γ) q D C S
  have hQ : Γ ⊢[PRAAx] le one Q := le_congr (.eqRefl one) fields.andE₁.eqSymm hq
  have dPos : Γ ⊢[PRAAx] le one d := le_congr (.eqRefl one) fields.andE₂.andE₁.eqSymm hD
  have hn : Γ ⊢[PRAAx] le one n := Order.succ_le_succ (zero_le m)
  have loc := smith_matrix_minimum_position p (succ H) d A n dPos hn
  have pivot := smith_matrix_minimum_divisible_cell p (succ H) Q d A n r c dPos hn loc.andE₁ loc.andE₂.andE₁
    (reduced_matrix_cell Q d A n r c hn loc.andE₁ loc.andE₂.andE₁ canonical)
  have original := monic_signed_product_of_factored_rows q D F S (pw p e) (pw p min) sign V Y hq hD
    (power_positive p e hp) (power_positive p min hp) previous pivot
  have scaled : Γ ⊢[PRAAx] product ≐ scalarVector Q d (pw p total) factor := by
    refine original.eqTrans ?_
    ipra_congr (scalarVector (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl Q, .eqRefl d, (pw_add p e min).eqSymm, .eqRefl factor]
  have sourceLive := monic_paid_smith_pivot_strict p D S H A n U V W hpc hD hn canonical paid
  have preserve := monic_smith_advance_preserves_determinant p D S U A m H e V hpc hD found sourceLive canonical
  let E := residueDeterminant Q T d U (smithStateField next 0) (smithStateField next 1)
  have nextPay : Γ ⊢[PRAAx] smithDeterminantPaid P C p H (productVector Q T d (smithStateField next 3) E) W := by
    have moved : Γ ⊢[PRAAx] productVector Q T d (productVector Q T d (smithStateField next 3) E) W ≐
        productVector Q T d (productVector Q T d V (residueDeterminant Q T d U A n)) W := by
      ipra_congr (productVector (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
        with [.eqRefl Q, .eqRefl T, .eqRefl d, preserve.eqSymm, .eqRefl W]
    exact moved.eqTrans paid
  have eEq : Γ ⊢[PRAAx] smithStateField next 2 ≐ total := smith_state_field_at R m total product 2
  have vEq : Γ ⊢[PRAAx] smithStateField next 3 ≐ product := smith_state_field_at R m total product 3
  have nextScale := vEq.eqTrans (scaled.eqTrans (scalar_power_congr Q d p factor eEq.eqSymm))
  have upper := monic_paid_scalar_factor_le p D S H (smithStateField next 2) (smithStateField next 3) factor E W
    hpc hD nextScale nextPay
  let e' := smithStateField next 2
  let b := pw p e'
  let t := pw p (monus (succ H) e')
  have mul : Γ ⊢[PRAAx] Q ≐ b*t :=
    fields.andE₁.eqTrans ((congrAp2 powF (eq_add_of_le (le_trans upper (le_of_lt (Order.lt_succ_of_le (le_refl H))))) (.eqRefl p)).eqTrans
      (pw_add p e' (monus (succ H) e')))
  exact .andI upper (divisible_row_congr Q d b nextScale.eqSymm
    (scalar_vector_divisible_residue Q d b t factor hQ (power_positive p e' hp) mul))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithExponentStep
