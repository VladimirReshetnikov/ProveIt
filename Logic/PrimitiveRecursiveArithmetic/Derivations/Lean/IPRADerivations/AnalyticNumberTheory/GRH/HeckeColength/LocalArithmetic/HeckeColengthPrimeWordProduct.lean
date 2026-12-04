import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthPrimeTensorContraction
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicResidueReadback

/-!
# Read the original prime word action as polynomial multiplication

Use the same coefficient word and true monic remainder at the
residue prime. This identifies the whole packed word of the original
prime-power packet action with the prime polynomial product.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthPrimeWordProduct

open_ipra exports
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthMonicResidueReadback (wordProductReadback monic_residue_word_product)
open HeckeColengthMonicResidueRepack (packResidueVector subst_packResidueVector pack_residue_vector_lt
  decoded_pack_equal_residues product_vector_congr_residues)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthMonicWordLift (liftMonicWord subst_liftMonicWord)
open HeckeColengthMonicWordMultiplication (reducedWordProduct reduced_word_product_lt)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthPrimeInverse (primeWordAction subst_primeWordAction)
open HeckeColengthPrimeTensorContraction (prime_word_action_of_lifted_monic_at)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_fields)
open HeckeColengthResidueAlgebra (productVector)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor subst_rawPacketFromTensor)
open HeckeColengthSelectedDeterminant (residueWordVector residue_word_vector_at)

set_option autoImplicit false
set_option maxHeartbeats 660000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private theorem subst_reduced_word_product {n : ℕ} (σ : Fin k → PTm n) (q N D F A B : PTm k) :
    Syn.subst σ (reducedWordProduct q N D F A B) =
      reducedWordProduct (Syn.subst σ q) (Syn.subst σ N) (Syn.subst σ D) (Syn.subst σ F)
        (Syn.subst σ A) (Syn.subst σ B) := by
  simp only [reducedWordProduct, rmod, pmul, subst_remAt, subst_four, PTm.subst_monus]

private theorem prime_tensor_word_product (p N D F S A W : PTm k)
    (hp : Γ ⊢[PRAAx] le two p) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw p D))
    (hN : Γ ⊢[PRAAx] le (D+D) N) (hW : Γ ⊢[PRAAx] lt W (pw p D)) :
    let C := monicProductWord p D F
    let P := rawPacketFromTensor p D C S
    let T := productTable P C
    let A₀ := packResidueVector p D A
    Γ ⊢[PRAAx] productVector p T D A (residueWordVector p D W) ≐
      residueWordVector p D (reducedWordProduct p N D F A₀ W) := by
  intro C P T A₀
  let d := width P
  let Q := modulus P
  let T₀ := productTable P (monicProductWord Q d F)
  let V := residueWordVector p D
  have fields := raw_packet_tensor_unit_fields (Γ := Γ) p D C S
  have qEq : Γ ⊢[PRAAx] Q ≐ p := fields.andE₁
  have dEq : Γ ⊢[PRAAx] d ≐ D := fields.andE₂.andE₁
  have bounds : Γ ⊢[PRAAx] pw p D ≐ pw Q d := congrAp2 powF dEq.eqSymm qEq.eqSymm
  have workingWidth : Γ ⊢[PRAAx] le (d+d) N := le_congr (congrAdd dEq.eqSymm dEq.eqSymm) (.eqRefl N) hN
  have pos := le_trans le_one_two hp
  have hA₀ : Γ ⊢[PRAAx] lt A₀ (pw p D) := pack_residue_vector_lt p D A pos
  have product := monic_residue_word_product P N F A₀ W (le_congr (.eqRefl two) qEq.eqSymm hp)
    (le_congr (.eqRefl one) dEq.eqSymm hD) (lt_congr (.eqRefl F) bounds hF) workingWidth
    (lt_congr (.eqRefl A₀) bounds hA₀) (lt_congr (.eqRefl W) bounds hW)
  have Tread : Γ ⊢[PRAAx] T₀ ≐ T := by
    unfold T₀ T C
    ipra_congr (productTable (var 0) (monicProductWord (var 1) (var 2) (var 3)) : PTm 4)
      with [.eqRefl P, qEq, dEq, .eqRefl F]
  have left : Γ ⊢[PRAAx] productVector Q T₀ d (residueWordVector Q d A₀) (residueWordVector Q d W) ≐
      productVector p T D (V A₀) (V W) := by
    unfold V
    ipra_congr (productVector (var 0) (var 1) (var 2)
      (residueWordVector (var 0) (var 2) (var 3)) (residueWordVector (var 0) (var 2) (var 4)) : PTm 5)
      with [qEq, Tread, dEq, .eqRefl A₀, .eqRefl W]
  have right : Γ ⊢[PRAAx] residueWordVector Q d (reducedWordProduct Q N d F A₀ W) ≐
      V (reducedWordProduct p N D F A₀ W) := by
    have widthEq := congrMonus (.eqRefl N) dEq
    have remEq : Γ ⊢[PRAAx] reducedWordProduct Q N d F A₀ W ≐ reducedWordProduct p N D F A₀ W :=
      remAt_congr qEq dEq widthEq (.eqRefl F)
        (four_congr mulProg qEq (.eqRefl N) (.eqRefl A₀) (.eqRefl W)) widthEq
    unfold V
    ipra_congr (residueWordVector (var 0) (var 1) (var 2) : PTm 3) with [qEq, dEq, remEq]
  have normalized := product_vector_congr_residues p T D A (V W) (V A₀) (V W) pos
    (decoded_pack_equal_residues p D A pos) (.allI (.impI (.eqRefl _)))
  exact normalized.eqTrans (left.eqSymm.eqTrans (product.eqTrans right))

/-- The word used by the original prime action is the reduced
polynomial product in the same prime basis. -/
theorem prime_word_action_polynomial_product (q p m N D F S s A W : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) (hpq : Γ ⊢[PRAAx] le p q)
    (multiple : Γ ⊢[PRAAx] q ≐ p*m) (hD : Γ ⊢[PRAAx] le one D)
    (hF : Γ ⊢[PRAAx] lt F (pw p D)) (hN : Γ ⊢[PRAAx] le (D+D) N) (hW : Γ ⊢[PRAAx] lt W (pw p D)) :
    let C := monicProductWord q D (liftMonicWord p q D F)
    let P := rawPacketFromTensor q D C S
    Γ ⊢[PRAAx] primeWordAction P C p A W ≐ reducedWordProduct p N D F (packResidueVector p D A) W := by
  intro C P
  let R := reducedWordProduct p N D F (packResidueVector p D A) W
  let V := primeWordAction P C p A W
  have pos : Γ ⊢[PRAAx] le one p := le_trans le_one_two hp
  have dEq := (raw_packet_tensor_unit_fields (Γ := Γ) q D C S).andE₂.andE₁
  have vFit : Γ ⊢[PRAAx] lt V (pw p D) :=
    lt_congr (.eqRefl V) (congrAp2 powF dEq (.eqRefl p)) (pack_residue_vector_lt p (width P) _ pos)
  have rFit : Γ ⊢[PRAAx] lt R (pw p D) :=
    reduced_word_product_lt p N D F (packResidueVector p D A) W hp hF (le_trans (le_add_right D D) hN)
  refine word_ext pos vFit rFit ?_
  let Δ := lt (var 0) (Syn.shift D) :: Γ.map Fm.shift
  let q' := Syn.shift q
  let p' := Syn.shift p
  let m' := Syn.shift m
  let D' := Syn.shift D
  let N' := Syn.shift N
  let F' := Syn.shift F
  let S' := Syn.shift S
  let s' := Syn.shift s
  let A' := Syn.shift A
  let W' := Syn.shift W
  let l : PTm (k+1) := var 0
  have live : Δ ⊢[PRAAx] lt l D' := Prf.hyp0
  have hq' : Δ ⊢[PRAAx] le two q' := (shift_two_le hq).wk
  have hp' : Δ ⊢[PRAAx] le two p' := (shift_two_le hp).wk
  have hD' : Δ ⊢[PRAAx] le one D' := (Order.shift_one_le hD).wk
  have bound : Δ ⊢[PRAAx] lt W' (pw p' D') := by
    simpa only [W', p', D', Syn.shift, pw, subst_ap2] using (Order.shift_lt hW).wk
  have monicBound : Δ ⊢[PRAAx] lt F' (pw p' D') := by
    simpa only [F', p', D', Syn.shift, pw, subst_ap2] using (Order.shift_lt hF).wk
  have workingWidth : Δ ⊢[PRAAx] le (D'+D') N' := by
    simpa only [D', N', Syn.shift, PTm.subst_add] using (Order.shift_le hN).wk
  have factor : Δ ⊢[PRAAx] q' ≐ p'*m' := by
    simpa only [q', p', m', Fm.shift, Fm.subst_eq, Syn.shift, PTm.subst_mul] using multiple.shift.wk
  have source := prime_word_action_of_lifted_monic_at q' p' m' D' F' S' s' A' W' l hq' hp'
    (Order.shift_le hpq).wk factor hD' live
  have product := prime_tensor_word_product p' N' D' F' s' A' W' hp' hD' monicBound workingWidth bound
  have result := source.eqTrans ((entry_congr product (.eqRefl l)).eqTrans
    (residue_word_vector_at p' D' (reducedWordProduct p' N' D' F' (packResidueVector p' D' A') W') l live))
  simpa only [Δ, C, P, R, V, q', p', m', D', N', F', S', s', A', W', l, Syn.shift, subst_primeWordAction,
    subst_rawPacketFromTensor, subst_monicProductWord, subst_liftMonicWord, subst_reduced_word_product,
    PTm.subst_add, subst_packResidueVector, coef, digit, Probability.ProductPower.dg] using result

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthPrimeWordProduct
