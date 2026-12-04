import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthPrimeWordProduct
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthPrimePolynomialInverse

/-!
# The original prime action cancels for a nonzero normalized row

The original irreducibility test supplies the modulus for the
bounded polynomial inverse. The exact action readback transfers
polynomial cancellation back to the actual packet.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthPrimeActionField

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage (primeCode)
open HeckeColengthIrreducibleSearch (monicIrreducibleBit subst_monicIrreducibleBit)
open HeckeColengthMonicResidueRepack (packResidueVector subst_packResidueVector pack_residue_vector_lt)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthMonicWordLift (liftMonicWord subst_liftMonicWord)
open HeckeColengthPackedMinor (width)
open HeckeColengthPrimeInverse (primeWordAction subst_primeWordAction primeActionInjective prime_action_injective_intro)
open HeckeColengthPrimePolynomialInverse (primePolynomialInverse prime_polynomial_inverse_correct reduced_word_product_cancel)
open HeckeColengthPrimeWordProduct (prime_word_action_polynomial_product)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_fields)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor subst_rawPacketFromTensor)

set_option autoImplicit false
set_option maxHeartbeats 760000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private theorem prime_word_action_cancel (q p m D F S A X Y : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) (hpq : Γ ⊢[PRAAx] le p q)
    (multiple : Γ ⊢[PRAAx] q ≐ p*m) (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p))
    (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw p D))
    (irreducible : Γ ⊢[PRAAx] monicIrreducibleBit p D F ≐ one)
    (nonzero : Γ ⊢[PRAAx] neg (packResidueVector p D A ≐ zero))
    (hX : Γ ⊢[PRAAx] lt X (pw p D)) (hY : Γ ⊢[PRAAx] lt Y (pw p D)) :
    let C := monicProductWord q D (liftMonicWord p q D F)
    let P := rawPacketFromTensor q D C S
    (Γ ⊢[PRAAx] primeWordAction P C p A X ≐ primeWordAction P C p A Y) →
    (Γ ⊢[PRAAx] X ≐ Y) := by
  intro C P same
  let N := D+succ D+D
  let G := packResidueVector p D A
  let J := primePolynomialInverse p N D F G
  have pos : Γ ⊢[PRAAx] le one p := le_trans le_one_two hp
  have fit : Γ ⊢[PRAAx] lt G (pw p D) := pack_residue_vector_lt p D A pos
  have widthThree : Γ ⊢[PRAAx] le (D+D+D) N :=
    Common.add_le_add (Common.add_le_add (le_refl D) (le_succ_self D)) (le_refl D)
  have widthTwo : Γ ⊢[PRAAx] le (D+D) N := le_trans (le_add_right (D+D) D) widthThree
  have inverse := prime_polynomial_inverse_correct p N D F G hp hpc hD (le_refl N) hF irreducible fit nonzero
  have left := prime_word_action_polynomial_product q p m N D F S zero A X hq hp hpq multiple hD hF widthTwo hX
  have right := prime_word_action_polynomial_product q p m N D F S zero A Y hq hp hpq multiple hD hF widthTwo hY
  exact reduced_word_product_cancel p N D F G J X Y hp hF widthThree fit inverse.andE₁ hX hY
    inverse.andE₂ (left.eqSymm.eqTrans (same.eqTrans right))

/-- At the residue prime, the original word action of a nonzero row
is injective under the actual monic irreducibility certificate. -/
theorem prime_action_injective_of_irreducible (q p m D F S A : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) (hpq : Γ ⊢[PRAAx] le p q)
    (multiple : Γ ⊢[PRAAx] q ≐ p*m) (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p))
    (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw p D))
    (irreducible : Γ ⊢[PRAAx] monicIrreducibleBit p D F ≐ one)
    (nonzero : Γ ⊢[PRAAx] neg (packResidueVector p D A ≐ zero)) :
    let C := monicProductWord q D (liftMonicWord p q D F)
    let P := rawPacketFromTensor q D C S
    Γ ⊢[PRAAx] primeActionInjective P C p A := by
  intro C P
  let K := pw p (width P)
  refine prime_action_injective_intro P C p A (.allI (.impI (.allI (.impI (.impI ?_)))))
  let i : PTm (k+2) := var 1
  let j : PTm (k+2) := var 0
  let q'' := Syn.shift (Syn.shift q)
  let p'' := Syn.shift (Syn.shift p)
  let m'' := Syn.shift (Syn.shift m)
  let D'' := Syn.shift (Syn.shift D)
  let F'' := Syn.shift (Syn.shift F)
  let S'' := Syn.shift (Syn.shift S)
  let A'' := Syn.shift (Syn.shift A)
  let C'' := monicProductWord q'' D'' (liftMonicWord p'' q'' D'' F'')
  let P'' := rawPacketFromTensor q'' D'' C'' S''
  let sameShifted := primeWordAction (Syn.shift (Syn.shift P)) (Syn.shift (Syn.shift C)) p'' A'' i ≐
    primeWordAction (Syn.shift (Syn.shift P)) (Syn.shift (Syn.shift C)) p'' A'' j
  let Δ := sameShifted :: lt j (Syn.shift (Syn.shift K)) ::
    (lt (var 0) (Syn.shift K) :: Γ.map Fm.shift).map Fm.shift
  have widthEq : Δ ⊢[PRAAx] width P'' ≐ D'' :=
    (raw_packet_tensor_unit_fields (Γ := Δ) q'' D'' C'' S'').andE₂.andE₁
  have rawI : Δ ⊢[PRAAx] (lt (var 0) (Syn.shift K)).shift := Prf.hyp0.wk.wk
  have rawJ : Δ ⊢[PRAAx] lt j (Syn.shift (Syn.shift K)) := Prf.hyp0.wk
  have iLive : Δ ⊢[PRAAx] lt i (pw p'' (width P'')) := by
    simpa only [K, P, C, P'', C'', q'', p'', D'', F'', S'', i, Fm.shift, Syn.shift, subst_lt, Syn.subst_var,
      Fin.succ_zero_eq_one, pw, width, subst_ap2, subst_fstT, subst_sndT, subst_monicProductWord,
      subst_liftMonicWord, subst_rawPacketFromTensor] using rawI
  have jLive : Δ ⊢[PRAAx] lt j (pw p'' (width P'')) := by
    simpa only [K, P, C, P'', C'', q'', p'', D'', F'', S'', Syn.shift, pw, width, subst_ap2, subst_fstT, subst_sndT,
      subst_monicProductWord, subst_liftMonicWord, subst_rawPacketFromTensor] using rawJ
  have hq' : Δ ⊢[PRAAx] le two q'' := (shift_two_le (shift_two_le hq)).wk.wk.wk
  have hp' : Δ ⊢[PRAAx] le two p'' := (shift_two_le (shift_two_le hp)).wk.wk.wk
  have hD' : Δ ⊢[PRAAx] le one D'' := (Order.shift_one_le (Order.shift_one_le hD)).wk.wk.wk
  have factor : Δ ⊢[PRAAx] q'' ≐ p''*m'' := by
    simpa only [Δ, List.map_cons, q'', p'', m'', Fm.shift, Fm.subst_eq, Syn.shift, PTm.subst_mul] using
      multiple.shift.shift.wk.wk.wk
  have code : Δ ⊢[PRAAx] le one (ap1 primeCode p'') := by
    simpa only [Δ, List.map_cons, p'', Syn.shift, subst_ap1] using
      (Order.shift_one_le (Order.shift_one_le hpc)).wk.wk.wk
  have fit : Δ ⊢[PRAAx] lt F'' (pw p'' D'') := by
    simpa only [Δ, List.map_cons, F'', p'', D'', Syn.shift, pw, subst_ap2] using
      (Order.shift_lt (Order.shift_lt hF)).wk.wk.wk
  have passed : Δ ⊢[PRAAx] monicIrreducibleBit p'' D'' F'' ≐ one := by
    simpa only [Δ, List.map_cons, p'', D'', F'', Fm.shift, Fm.subst_eq, Syn.shift, subst_monicIrreducibleBit,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using irreducible.shift.shift.wk.wk.wk
  have nz : Δ ⊢[PRAAx] neg (packResidueVector p'' D'' A'' ≐ zero) := by
    simpa only [Δ, List.map_cons, p'', D'', A'', Fm.shift, subst_neg, Fm.subst_eq, Syn.shift,
      subst_packResidueVector, ConciseIPRA.PTm.subst_zero] using nonzero.shift.shift.wk.wk.wk
  have same : Δ ⊢[PRAAx] primeWordAction P'' C'' p'' A'' i ≐ primeWordAction P'' C'' p'' A'' j := by
    simpa only [Δ, sameShifted, P, C, P'', C'', q'', p'', D'', F'', S'', Syn.shift, subst_monicProductWord,
      subst_liftMonicWord, subst_rawPacketFromTensor] using (Prf.hyp0 : Δ ⊢[PRAAx] sameShifted)
  exact prime_word_action_cancel q'' p'' m'' D'' F'' S'' A'' i j hq' hp'
    (Order.shift_le (Order.shift_le hpq)).wk.wk.wk factor code hD' fit passed nz
    (lt_congr (.eqRefl i) (congrAp2 powF widthEq (.eqRefl p'')) iLive)
    (lt_congr (.eqRefl j) (congrAp2 powF widthEq (.eqRefl p'')) jLive) same

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthPrimeActionField
