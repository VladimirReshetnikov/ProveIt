import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicTensor
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthRawPivotUnitReading
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Polynomials.MonicDegree

/-!
# The unit search on the generated monic tensor

The power basis has constant basis vector 1 at index zero. If the
base is at least two, its one-digit representative is accepted by
the original bounded unit check.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMonicUnitReading

open_ipra exports
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)
open LeanProofs.IPRA.Foundations.RuntimeAdjacentPermutationSwap (digit_congr)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (pw_lt_exp)
open HeckeColengthMonicTensor
  (monicPowerWord monicProductWord subst_monicProductWord monic_product_table_at)
open HeckeColengthPackedMinor (width modulus residuePacket)
open HeckeColengthPivotMatrix (pivotMatrix unitVector)
open HeckeColengthRawPivotUnitReading (raw_packet_pivot_determinant)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthQuotientWitness (scaledUnit vector_agreement_reflect)
open HeckeColengthResidueAlgebra (product_vector_at)
open HeckeColengthResidueDeterminant (residueDeterminant)
open HeckeColengthResidueUnitDeterminant (residueDimensions rawPacketFromTensor)
open HeckeColengthResidueUnitSearch
open HeckeColengthSelectedDeterminant (residueWordVector residue_word_vector_at)
open TerminalJetResidueProducts
  (columnSum column_sum_elementary_left product_coordinate_elementary_right)

set_option autoImplicit false
set_option maxHeartbeats 450000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private theorem power_digit_lt (q j l : PTm k) (hq : Γ ⊢[PRAAx] le two q)
    (h : Γ ⊢[PRAAx] lt j l) : Γ ⊢[PRAAx] digit q (pw q j) l ≐ eqb l j := by
  have positive := Common.pos_of_one_le (zero_lt_pw (le_trans le_one_two hq) l)
  have quot := (Division.div_mod_of_lt positive (pw_lt_exp hq h)).andE₁
  exact ((congrAp2 remF quot (.eqRefl q)).eqTrans (rem_zero q)).eqTrans
    (eqb_zero_of_gt h).eqSymm

private theorem power_digit_eq (q j l : PTm k) (hq : Γ ⊢[PRAAx] le two q)
    (h : Γ ⊢[PRAAx] l ≐ j) : Γ ⊢[PRAAx] digit q (pw q j) l ≐ eqb l j := by
  have hq' := Common.pos_of_one_le (le_trans le_one_two hq)
  have positive := Common.pos_of_one_le (zero_lt_pw (le_trans le_one_two hq) l)
  have factor : Γ ⊢[PRAAx] pw q j ≐ pw q l * one :=
    (congrAp2 powF h.eqSymm (.eqRefl q)).eqTrans (by ipra_ring)
  have quot := Division.quo_eq_mul positive factor
  exact ((congrAp2 remF quot (.eqRefl q)).eqTrans (Division.div_mod_of_lt hq' hq).andE₂).eqTrans
    (eqb_of_eq h).eqSymm

private theorem power_digit_gt (q j l : PTm k) (hq : Γ ⊢[PRAAx] le two q)
    (h : Γ ⊢[PRAAx] lt l j) : Γ ⊢[PRAAx] digit q (pw q j) l ≐ eqb l j := by
  let d := monus j (succ l)
  have hq' := Common.pos_of_one_le (le_trans le_one_two hq)
  have positive := Common.pos_of_one_le (zero_lt_pw (le_trans le_one_two hq) l)
  have exponent : Γ ⊢[PRAAx] j ≐ l + succ d :=
    (eq_add_of_le h).eqTrans ((succ_add l d).eqTrans (add_succ l d).eqSymm)
  have quot := Division.quo_eq_mul positive
    ((congrAp2 powF exponent (.eqRefl q)).eqTrans (pw_add q l (succ d)))
  have split : Γ ⊢[PRAAx] pw q (succ d) ≐ zero + q * pw q d :=
    (pw_succ q d).eqTrans ((mul_comm (pw q d) q).eqTrans (zero_add _).eqSymm)
  have remains := (congrAp2 remF split (.eqRefl q)).eqTrans
    ((Division.div_mod_add_mul hq').andE₂.eqTrans (rem_zero q))
  exact ((congrAp2 remF quot (.eqRefl q)).eqTrans remains).eqTrans (eqb_zero_of_lt h).eqSymm

/-- Reduction of a single power has exactly its one nonzero digit
at that power's exponent in every base of at least two. -/
theorem power_digit (q j l : PTm k) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] digit q (pw q j) l ≐ eqb l j := by
  refine .orE (le_total l j) ?_ ?_
  · exact .orE (lt_or_eq_of_le Prf.hyp0)
      (power_digit_gt q j l hq.wk.wk Prf.hyp0)
      (power_digit_eq q j l hq.wk.wk Prf.hyp0)
  · exact .orE (lt_or_eq_of_le Prf.hyp0)
      (power_digit_lt q j l hq.wk.wk Prf.hyp0)
      (power_digit_eq q j l hq.wk.wk Prf.hyp0.eqSymm)

private theorem monic_power_zero_left (q D F j : PTm k) (hq : Γ ⊢[PRAAx] le two q)
    (hF : Γ ⊢[PRAAx] lt F (pw q D)) (hj : Γ ⊢[PRAAx] lt j D) :
    Γ ⊢[PRAAx] monicPowerWord q D F zero j ≐ pw q j := by
  have inBase := pw_lt_exp hq hj
  unfold monicPowerWord
  have hA : Γ ⊢[PRAAx] pw q (zero+j) ≐ pw q j := congrAp2 powF (zero_add j) (.eqRefl q)
  have inRange := lt_congr hA.eqSymm (.eqRefl _) inBase
  exact (rem_of_low q D D F (pw q (zero+j)) hq hF inRange).eqTrans hA

private theorem candidate_one_coordinates (q D : PTm k) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift D) ⟶
      entry (Syn.shift (residueWordVector q D one)) (var 0) ≐ eqb (Syn.shift (zero : PTm k)) (var 0)) := by
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift D) :: Γ.map Fm.shift
  let q' := Syn.shift q
  let D' := Syn.shift D
  let l : PTm (k+1) := var 0
  have hq' : Δ ⊢[PRAAx] le two q' := by simpa [Δ, q', Fm.shift, Syn.shift] using hq.shift.wk
  have swapped : Δ ⊢[PRAAx] eqb l zero ≐ eqb zero l :=
    congrMonus (.eqRefl one) (add_comm (monus l zero) (monus zero l))
  have eq := (residue_word_vector_at q' D' one l (Prf.hyp0 : Δ ⊢[PRAAx] lt l D')).eqTrans
    ((digit_congr (.eqRefl q') (pw_zero q').eqSymm (.eqRefl l)).eqTrans
      ((power_digit q' zero l hq').eqTrans swapped))
  simpa only [Δ, q', D', l, Syn.shift, residueWordVector, TerminalRowMultiplicity.subst_digitRows,
    ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ] using eq

private theorem candidate_one_product_at (P F i l : PTm k)
    (hq : Γ ⊢[PRAAx] le two (modulus P)) (hD : Γ ⊢[PRAAx] le one (width P))
    (hF : Γ ⊢[PRAAx] lt F (pw (modulus P) (width P)))
    (hi : Γ ⊢[PRAAx] lt i (width P)) (hl : Γ ⊢[PRAAx] lt l (width P)) :
    let C := monicProductWord (modulus P) (width P) F
    Γ ⊢[PRAAx] entry (unitProduct P C one i) l ≐ entry (coordinateVector (width P) i) l := by
  let q := modulus P
  let D := width P
  let C := monicProductWord q D F
  let T := productTable P C
  let A := residueWordVector q D one
  let E := coordinateVector D i
  have hE : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift D) ⟶
      entry (Syn.shift E) (var 0) ≐ eqb (var 0) (Syn.shift i)) := by
    refine .allI (.impI ?_)
    simpa only [E, Syn.shift, subst_coordinateVector] using
      coordinate_vector_at (Syn.shift D) (Syn.shift i) (var 0) Prf.hyp0
  have product := (product_vector_at q T D A E l hl).eqTrans
    (product_coordinate_elementary_right q T D A E i l hi hE)
  have constant := (column_sum_elementary_left T D A zero i l hD (candidate_one_coordinates q D hq)).eqTrans
    ((monic_product_table_at P F zero i l (le_trans le_one_two hq) hD hD hi hl).eqTrans
      ((digit_congr (.eqRefl q) (monic_power_zero_left q D F i hq hF hi) (.eqRefl l)).eqTrans
        (power_digit q i l hq)))
  have rem : Γ ⊢[PRAAx] rem (eqb l i) q ≐ eqb l i :=
    (Division.div_mod_of_lt (Common.pos_of_one_le (le_trans le_one_two hq))
      (lt_of_le_of_lt (Common.eqb_le_one l i) hq)).andE₂
  exact product.eqTrans ((congrAp2 remF constant (.eqRefl q)).eqTrans
    (rem.eqTrans (coordinate_vector_at D i l hl).eqSymm))

private theorem candidate_one_check (P F i : PTm k)
    (hq : Γ ⊢[PRAAx] le two (modulus P)) (hD : Γ ⊢[PRAAx] le one (width P))
    (hF : Γ ⊢[PRAAx] lt F (pw (modulus P) (width P))) (hi : Γ ⊢[PRAAx] lt i (width P)) :
    Γ ⊢[PRAAx] unitCheck P (monicProductWord (modulus P) (width P) F) one i ≐ one := by
  let D := width P
  let C := monicProductWord (modulus P) D F
  refine (vector_agreement_reflect (unitProduct P C one i) (coordinateVector D i) D).iffMpr ?_
  change Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift D) ⟶
    entry (Syn.shift (unitProduct P C one i)) (var 0) ≐ entry (Syn.shift (coordinateVector D i)) (var 0))
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift D) :: Γ.map Fm.shift
  let P' := Syn.shift P
  let F' := Syn.shift F
  let i' := Syn.shift i
  have hq' : Δ ⊢[PRAAx] le two (modulus P') := by
    simpa [Δ, P', Fm.shift, Syn.shift] using hq.shift.wk
  have hD' : Δ ⊢[PRAAx] le one (width P') := by
    simpa [Δ, P', Fm.shift, Syn.shift] using hD.shift.wk
  have hF' : Δ ⊢[PRAAx] lt F' (pw (modulus P') (width P')) := by
    simpa only [Δ, P', F', Fm.shift, Syn.shift, subst_lt, subst_ap2, subst_fstT, subst_sndT] using hF.shift.wk
  have hi' : Δ ⊢[PRAAx] lt i' (width P') := by
    simpa only [Δ, P', i', Fm.shift, Syn.shift, subst_lt, subst_fstT, subst_sndT] using hi.shift.wk
  have live : Δ ⊢[PRAAx] lt (var 0) (width P') := by
    simpa only [Δ, D, P', Syn.shift, subst_fstT, subst_sndT] using
      (Prf.hyp0 : Δ ⊢[PRAAx] lt (var 0) (Syn.shift D))
  simpa only [Δ, D, C, P', F', i', Syn.shift, subst_unitProduct, subst_monicProductWord, subst_coordinateVector,
    subst_fstT, subst_sndT, ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ] using
    candidate_one_product_at P' F' i' (var 0) hq' hD' hF' hi' live

/-- Candidate one passes the actual elementary-vector certificate for
the monic tensor whose lower coefficient word is in range. -/
theorem monic_candidate_one_accepted (P F : PTm k)
    (hq : Γ ⊢[PRAAx] le two (modulus P)) (hD : Γ ⊢[PRAAx] le one (width P))
    (hF : Γ ⊢[PRAAx] lt F (pw (modulus P) (width P))) :
    Γ ⊢[PRAAx] unitBit P (monicProductWord (modulus P) (width P) F) one ≐ one := by
  let D := width P
  let C := monicProductWord (modulus P) D F
  refine (unit_bit_reflect P C one).iffMpr ?_
  change Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift D) ⟶ unitCheck (Syn.shift P) (Syn.shift C) (Syn.shift one) (var 0) ≐ one)
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift D) :: Γ.map Fm.shift
  let P' := Syn.shift P
  let F' := Syn.shift F
  have hq' : Δ ⊢[PRAAx] le two (modulus P') := by
    simpa [Δ, P', Fm.shift, Syn.shift] using hq.shift.wk
  have hD' : Δ ⊢[PRAAx] le one (width P') := by
    simpa [Δ, P', Fm.shift, Syn.shift] using hD.shift.wk
  have hF' : Δ ⊢[PRAAx] lt F' (pw (modulus P') (width P')) := by
    simpa only [Δ, P', F', Fm.shift, Syn.shift, subst_lt, subst_ap2, subst_fstT, subst_sndT] using hF.shift.wk
  have live : Δ ⊢[PRAAx] lt (var 0) (width P') := by
    simpa only [Δ, D, P', Syn.shift, subst_fstT, subst_sndT] using
      (Prf.hyp0 : Δ ⊢[PRAAx] lt (var 0) (Syn.shift D))
  simpa only [Δ, D, C, P', F', Syn.shift, subst_monicProductWord, subst_fstT, subst_sndT,
    ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ] using
    candidate_one_check P' F' (var 0) hq' hD' hF' live

/-- The search feeding the monic tensor's generated raw matrix has
a witness in its literal search interval. -/
theorem monic_tensor_unit_search_succeeds (q D F : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D)
    (hF : Γ ⊢[PRAAx] lt F (pw q D)) :
    Γ ⊢[PRAAx] lt (residueUnitWord (residueDimensions q D) (monicProductWord q D F)) (pw q D) := by
  let P := residueDimensions q D
  let C := monicProductWord q D F
  have read := fst_pair (Γ := Γ) (pairT q D) (pairT zero (pairT zero zero))
  have qEq : Γ ⊢[PRAAx] modulus P ≐ q := (congrFst read).eqTrans (fst_pair q D)
  have dEq : Γ ⊢[PRAAx] width P ≐ D := (congrSnd read).eqTrans (snd_pair q D)
  have boundEq : Γ ⊢[PRAAx] pw (modulus P) (width P) ≐ pw q D := congrAp2 powF dEq qEq
  have tensorEq : Γ ⊢[PRAAx] monicProductWord (modulus P) (width P) F ≐ C := by
    ipra_congr (monicProductWord (var 0) (var 1) (var 2) : PTm 3) with [qEq, dEq, .eqRefl F]
  have pass := monic_candidate_one_accepted P F (le_congr (.eqRefl two) qEq.eqSymm hq)
    (le_congr (.eqRefl one) dEq.eqSymm hD) (lt_congr (.eqRefl F) boundEq.eqSymm hF)
  have test : Γ ⊢[PRAAx] unitBit P C one ≐ unitBit P (monicProductWord (modulus P) (width P) F) one := by
    ipra_congr (unitBit (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl P, tensorEq.eqSymm, .eqRefl one]
  have inRange := lt_congr (pw_zero q) boundEq.eqSymm (pw_lt_exp hq hD)
  exact lt_congr (.eqRefl _) boundEq (residue_unit_word_of_witness P C one inRange (test.eqTrans pass))

/-- The exact pivot determinant of the generated monic raw packet
uses its computed unit. The unit search succeeds from the coefficient
word's own width and modulus bounds. -/
theorem monic_raw_packet_pivot_determinant (q D F S Q a p m l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D)
    (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hp : Γ ⊢[PRAAx] lt p m) (hl : Γ ⊢[PRAAx] lt l D) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    Γ ⊢[PRAAx] entry (residueDeterminant (modulus P) (productTable P C) (width P) (unitVector P)
      (pivotMatrix P C Q a p m) m) l ≐ entry (scaledUnit P a) l :=
  raw_packet_pivot_determinant q D (monicProductWord q D F) S Q a p m l hp hl (le_trans le_one_two hq)
    (monic_tensor_unit_search_succeeds q D F hq hD hF)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMonicUnitReading
