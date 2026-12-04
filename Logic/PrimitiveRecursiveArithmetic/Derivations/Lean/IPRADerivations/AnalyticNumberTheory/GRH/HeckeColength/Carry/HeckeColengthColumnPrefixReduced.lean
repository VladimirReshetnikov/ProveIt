import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthColumnPrefixLive

/-!
# Reduced coordinates at the current carrying column
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthColumnPrefixReduced

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage (primeCode)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthCarryReducedColumn (scaled_carry_source_column_reduced)
open HeckeColengthCarryScale (scaledCarryTable)
open HeckeColengthColumnPrefix
  (carryColumnPrefix subst_carryColumnPrefix carry_column_prefix_zero carry_column_prefix_succ)
open HeckeColengthColumnPrefixLive (monic_prescribed_column_prefix_live)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthMonicWordLift (prescribedMonicWord)
open HeckeColengthNormalizedColumn (divisibleSourceColumn subst_divisibleSourceColumn)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPivotMatrix (sourceColumn subst_sourceColumn)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)

set_option autoImplicit false
set_option maxHeartbeats 460000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- Transport the actual column formula when its matrix or column address
is read back as an equal open term. -/
theorem divisible_source_column_matrix_congr (q D b m : PTm k) {A B j s : PTm k}
    (same : Γ ⊢[PRAAx] A ≐ B) (address : Γ ⊢[PRAAx] j ≐ s)
    (old : Γ ⊢[PRAAx] divisibleSourceColumn q D b (sourceColumn A m j) m) :
    Γ ⊢[PRAAx] divisibleSourceColumn q D b (sourceColumn B m s) m := by
  let Φ : Fm PTm 6 := divisibleSourceColumn (var 0) (var 1) (var 2) (sourceColumn (var 3) (var 4) (var 5)) (var 4)
  have hOld : Γ ⊢[PRAAx] Φ.subst ![q,D,b,A,m,j] := by
    simpa [Φ, subst_divisibleSourceColumn, subst_sourceColumn] using old
  have eqs : ∀ i : Fin 6, Γ ⊢[PRAAx] ![q,D,b,A,m,j] i ≐ ![q,D,b,B,m,s] i := by
    intro i
    fin_cases i <;> first | exact same | exact address | exact .eqRefl _
  simpa [Φ, subst_divisibleSourceColumn, subst_sourceColumn] using Prf.eqSubst Φ _ _ eqs hOld

/-- The actual current column is reduced at every computed stage. -/
theorem monic_prescribed_column_prefix_source_reduced (p D S A E m H J : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D)) (hJ : Γ ⊢[PRAAx] lt J m) :
    let q := pw p (succ H)
    let C := monicProductWord q D (prescribedMonicWord p (succ H) D)
    let P := rawPacketFromTensor q D C S
    (Γ ⊢[PRAAx] divisibleSourceColumn (modulus P) (width P) one (sourceColumn A m zero) m) →
    (Γ ⊢[PRAAx] divisibleSourceColumn (modulus P) (width P) one
      (sourceColumn (carryColumnPrefix P C A p E m J) m J) m) := by
  intro q C P first
  let stage (N : PTm k) := carryColumnPrefix P C A p E m N
  let Q := modulus P
  let d := width P
  have hq := raw_packet_modulus_positive q D C S (pw_one_le (le_trans le_one_two (prime_of_test hpc).andE₁) (succ H))
  refine .orE (zero_or_succ J) ?_ ?_
  · have jZero : (J ≐ zero) :: Γ ⊢[PRAAx] J ≐ zero := Prf.hyp0
    have eq : (J ≐ zero) :: Γ ⊢[PRAAx] stage J ≐ stage zero := by
      ipra_congr (carryColumnPrefix (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : PTm 7)
        with [.eqRefl P, .eqRefl C, .eqRefl A, .eqRefl p, .eqRefl E, .eqRefl m, jZero]
    exact divisible_source_column_matrix_congr Q d one m
      ((eq.eqTrans (carry_column_prefix_zero P C A p E m).wk).eqSymm) jZero.eqSymm first.wk
  · let j := pred J
    let B := stage j
    let a := pw p (entry E j)
    let after := scaledCarryTable P C B a m j
    let Δ := (J ≐ succ j) :: Γ
    have jSucc : Δ ⊢[PRAAx] J ≐ succ j := Prf.hyp0
    have next : Δ ⊢[PRAAx] lt (succ j) m := lt_congr jSucc (.eqRefl m) hJ.wk
    have before : Δ ⊢[PRAAx] lt j m := lt_of_lt_of_le (le_refl (succ j)) (le_of_lt next)
    have live := monic_prescribed_column_prefix_live p D S A E m H j hpc.wk hD.wk found.wk before first.wk
    have reduced := scaled_carry_source_column_reduced P C B a m j J hq.wk hJ.wk live
    have eq : Δ ⊢[PRAAx] stage J ≐ stage (succ j) := by
      ipra_congr (carryColumnPrefix (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : PTm 7)
        with [.eqRefl P, .eqRefl C, .eqRefl A, .eqRefl p, .eqRefl E, .eqRefl m, jSucc]
    have same : Δ ⊢[PRAAx] stage J ≐ after := eq.eqTrans (carry_column_prefix_succ P C A p E m j).wk
    exact divisible_source_column_matrix_congr Q d one m same.eqSymm (.eqRefl J) reduced

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthColumnPrefixReduced
