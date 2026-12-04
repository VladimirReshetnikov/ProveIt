import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColengthResidueSums
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColengthResidueZeroFold
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColengthMonicCommutative

/-!
# The fixed monic residue product passes through a weighted sum

Read the original weighted program one prefix at a time. Its precise
vector code advances by reduced addition, and the same multiplication
tensor sends every new weighted term to the weighted product term.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMonicWeightedProduct

open_ipra exports
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthMonicCommutative (monic_raw_product_vector_comm)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor subst_rawPacketFromTensor)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_fields)
open HeckeColengthResidueAlgebra
  (productVector subst_productVector product_vector_at packed_vectors_eq_of_entries)
open HeckeColengthResidueAdd (sumVector subst_sumVector product_vector_add_right)
open HeckeColengthResidueZeroFold (product_vector_zero)
open HeckeColengthResidueSums
  (scalarVector subst_scalarVector scalar_vector_at scalar_vector_coordinates
    weightedVector subst_weightedVector weighted_vector_succ weighted_vector_zero_coordinates)
open TerminalJetResidueProducts
  (product_coordinate_scale_left subst_zeroCoordinates zero_coordinates_at)

set_option autoImplicit false
set_option maxHeartbeats 620000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private theorem product_congr (q T D : PTm k) {A A' B B' : PTm k}
    (ha : Γ ⊢[PRAAx] A ≐ A') (hb : Γ ⊢[PRAAx] B ≐ B') :
    Γ ⊢[PRAAx] productVector q T D A B ≐ productVector q T D A' B' := by
  ipra_congr (productVector (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [.eqRefl q, .eqRefl T, .eqRefl D, ha, hb]

private theorem sum_congr (q D : PTm k) {A A' B B' : PTm k}
    (ha : Γ ⊢[PRAAx] A ≐ A') (hb : Γ ⊢[PRAAx] B ≐ B') :
    Γ ⊢[PRAAx] sumVector q D A B ≐ sumVector q D A' B' := by
  ipra_congr (sumVector (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [.eqRefl q, .eqRefl D, ha, hb]

private theorem scalar_congr (q D : PTm k) {a a' B B' : PTm k}
    (ha : Γ ⊢[PRAAx] a ≐ a') (hb : Γ ⊢[PRAAx] B ≐ B') :
    Γ ⊢[PRAAx] scalarVector q D a B ≐ scalarVector q D a' B' := by
  ipra_congr (scalarVector (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [.eqRefl q, .eqRefl D, ha, hb]

private theorem scalar_product_left (q T D a A B : PTm k) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] productVector q T D (scalarVector q D a A) B ≐ scalarVector q D a (productVector q T D A B) := by
  refine packed_vectors_eq_of_entries D _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift D) :: Γ.map Fm.shift
  let q' := Syn.shift q
  let T' := Syn.shift T
  let D' := Syn.shift D
  let a' := Syn.shift a
  let A' := Syn.shift A
  let B' := Syn.shift B
  let S := scalarVector q' D' a' A'
  let l : PTm (k+1) := var 0
  have hl : Δ ⊢[PRAAx] lt l D' := Prf.hyp0
  have left := product_vector_at q' T' D' S B' l hl
  have pull := product_coordinate_scale_left (Γ := Δ) q' T' D' A' S B' a' l (Order.shift_one_le hq).wk
    (scalar_vector_coordinates (Γ := Δ) q' D' a' A')
  have read := (product_vector_at q' T' D' A' B' l hl).eqSymm
  have scalar := scalar_vector_at q' D' a' (productVector q' T' D' A' B') l hl
  have result := left.eqTrans (pull.eqTrans
    ((congrAp2 remF (congrMul (.eqRefl a') read) (.eqRefl q')).eqTrans scalar.eqSymm))
  simpa only [Δ, q', T', D', a', A', B', S, l, Syn.shift, subst_productVector, subst_scalarVector] using result

/-- The actual generated monic product commutes with a natural
scalar on the right, as an equality of packed vector codes. -/
theorem monic_raw_product_scalar_right (q D F S a A B : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hD : Γ ⊢[PRAAx] le one D) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let q₀ := modulus P
    let T := productTable P C
    let D₀ := width P
    Γ ⊢[PRAAx] productVector q₀ T D₀ A (scalarVector q₀ D₀ a B) ≐
      scalarVector q₀ D₀ a (productVector q₀ T D₀ A B) := by
  intro C P q₀ T D₀
  have fields := raw_packet_tensor_unit_fields (Γ := Γ) q D C S
  have pos : Γ ⊢[PRAAx] le one q₀ := le_congr (.eqRefl one) fields.andE₁.eqSymm hq
  exact (monic_raw_product_vector_comm q D F S A (scalarVector q₀ D₀ a B) hq hD).eqTrans
    ((scalar_product_left q₀ T D₀ a B A pos).eqTrans
      (scalar_congr q₀ D₀ (.eqRefl a) (monic_raw_product_vector_comm q D F S B A hq hD)))

private theorem weighted_product_zero (w f v g : PTm 2) (q T D A x y : PTm k) :
    Γ ⊢[PRAAx] productVector q T D A (weightedVector w f q D zero x) ≐ weightedVector v g q D zero y := by
  have left := product_vector_zero (Γ := Γ) q T D A (weightedVector w f q D zero x)
    (.orI₂ (weighted_vector_zero_coordinates w f q D x))
  have right := weighted_vector_zero_coordinates (Γ := Γ) v g q D y
  refine packed_vectors_eq_of_entries D _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ (.allI (.impI ?_))
  exact (left.allOpen.wk.impE Prf.hyp0).eqTrans (right.allOpen.wk.impE Prf.hyp0).eqSymm

/-- Pull a fixed left factor through the full literal weighted residue
sum. The output body supplies the matching products and the same weights. -/
theorem monic_raw_product_weighted (w f v g : PTm 2) (q D F S A N x y : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hD : Γ ⊢[PRAAx] le one D) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let q₀ := modulus P
    let T := productTable P C
    let D₀ := width P
    (Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      (inst2 w (var 0) (Syn.shift x) ≐ inst2 v (var 0) (Syn.shift y)) ⋏
      (productVector (Syn.shift q₀) (Syn.shift T) (Syn.shift D₀) (Syn.shift A)
        (inst2 f (var 0) (Syn.shift x)) ≐ inst2 g (var 0) (Syn.shift y)))) →
    (Γ ⊢[PRAAx] productVector q₀ T D₀ A (weightedVector w f q₀ D₀ N x) ≐ weightedVector v g q₀ D₀ N y) := by
  intro C P q₀ T D₀ values
  let q₀' := Syn.shift q₀
  let T' := Syn.shift T
  let D₀' := Syn.shift D₀
  let A' := Syn.shift A
  let x' := Syn.shift x
  let y' := Syn.shift y
  let i : PTm (k+1) := var 0
  let I : Fm PTm (k+1) := productVector q₀' T' D₀' A' (weightedVector w f q₀' D₀' i x') ≐
    weightedVector v g q₀' D₀' i y'
  have atEnd : Γ ⊢[PRAAx] I.subst (Syn.inst N) := by
    refine qfIndUpTo N trivial ?_ ?_
    · simpa only [I, q₀', T', D₀', A', x', y', i, Fm.subst_eq, subst_productVector, subst_weightedVector,
        Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using weighted_product_zero (Γ := Γ) w f v g q₀ T D₀ A x y
    · refine .impI ?_
      let Δ := lt i (Syn.shift N) :: I :: Γ.map Fm.shift
      let q' := Syn.shift q
      let D' := Syn.shift D
      let F' := Syn.shift F
      let S' := Syn.shift S
      let a := inst2 w i x'
      let V := inst2 f i x'
      let Y := inst2 g i y'
      have fields := raw_packet_tensor_unit_fields (Γ := Γ) q D C S
      have pos : Γ ⊢[PRAAx] le one q₀ := le_congr (.eqRefl one) fields.andE₁.eqSymm hq
      have pos' : Δ ⊢[PRAAx] le one q₀' := (Order.shift_one_le pos).wk.wk
      have known := values.allOpen.wk.wk.impE (Prf.hyp0 : Δ ⊢[PRAAx] lt i (Syn.shift N))
      have scale : Δ ⊢[PRAAx] productVector q₀' T' D₀' A' (scalarVector q₀' D₀' a V) ≐
          scalarVector q₀' D₀' a (productVector q₀' T' D₀' A' V) := by
        simpa only [q₀', T', D₀', q₀, T, D₀, P, C, q', D', F', S', Syn.shift, modulus, width,
          subst_rawPacketFromTensor, subst_monicProductWord, subst_productTable, subst_fstT, subst_sndT] using
          monic_raw_product_scalar_right q' D' F' S' a A' V (Order.shift_one_le hq).wk.wk (Order.shift_one_le hD).wk.wk
      have old : Δ ⊢[PRAAx] I := Prf.hyp0.wk
      have left := product_congr q₀' T' D₀' (.eqRefl A') (weighted_vector_succ w f q₀' D₀' i x' pos')
      have middle := product_vector_add_right q₀' T' D₀' A' (weightedVector w f q₀' D₀' i x')
        (scalarVector q₀' D₀' a V) pos'
      have next := scale.eqTrans (scalar_congr q₀' D₀' known.andE₁ known.andE₂)
      have step := left.eqTrans (middle.eqTrans ((sum_congr q₀' D₀' old next).eqTrans
        (weighted_vector_succ v g q₀' D₀' i y' pos').eqSymm))
      simpa only [I, q₀', T', D₀', A', x', y', i, Fm.subst_eq, subst_productVector, subst_weightedVector,
        Syn.subst_var, Syn.repl_zero, subst_repl_shift] using step
  simpa only [I, q₀', T', D₀', A', x', y', i, Fm.subst_eq, subst_productVector, subst_weightedVector,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using atEnd

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMonicWeightedProduct
