import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthAverageCandidateSource
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthPaidScalarQuotientReading

/-! Read the exact scalar data supplied by the computed trace to the
native paid source minor, including its determinant's precision loss. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthAveragePaidTraceReading

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open HeckeColengthAverageCandidateSource (average_orbit_candidate_matches_integer decodedIntegralAverageNumerator
  decodedPaddedOrbitMinor selected_average_determinant_valuation_budget selected_average_trace_reads_integral_numerator)
open HeckeColengthAverageComputedTrace (orbitTraceWorkingPrecision orbitTraceScalarPacket computedAverageMonomialTrace)
open HeckeColengthAverageMomentWeight (momentProfile momentWeight)
open HeckeColengthAverageOrbitMinorSearch (orbitMinorSearch orbitMinorRows orbitMinorColumns orbitMinorCandidateDet)
open HeckeColengthAverageOrbitRankSearch (orbitRank orbitRankOffset orbit_rank_selected_nonzero)
open HeckeColengthAverageScalarDetReading (average_scalar_modulus_reads)
open HeckeColengthAverageSelectedTrace (selectedAverageTraceNumerator)
open HeckeColengthExponentWords (exponentCount)
open HeckeColengthPackedMinor (modulus)
open HeckeColengthPaidScalarQuotientReading (paid_scalar_quotient_matches_cofactor)
open StandardArithmetic (holds_lt holds_le eval_pw eval_add eval_succ eval_factF)
open LeanProofs.IPRA.Foundations.RuntimePermutationFactorialBound (factorial)

set_option autoImplicit false
set_option maxHeartbeats 640000

variable {k : ℕ}

/-- The literal computed rank, candidate, numerator and returned quotient
supply the signed native readbacks at the actual paid precision. The
search liveness hypothesis is discharged by its original source rank. -/
theorem computed_average_paid_trace_data (p K d a r t f c : PTm k) (e : Fin k → ℕ)
    (hp : Nat.Prime (termValue p e)) (hK : 1 < termValue K e)
    (m : Fin (termValue (exponentCount (momentProfile K d)) e)) :
    let R := orbitTraceScalarPacket p K d c
    let B := pw K d
    let o := orbitRankOffset R one K d a r t B
    let n := orbitRank R one K d a r t B
    let w := orbitMinorSearch R one K d a r t n
    let D := orbitMinorCandidateDet R one K d a r t n w
    let h := orbitTraceWorkingPrecision K d c
    let Y := selectedAverageTraceNumerator R one K d a r t p h f (num m.val)
      (orbitMinorRows K d n w) (orbitMinorColumns K d n w) n zero
    let W := momentWeight K d (num m.val) p h f
    let X := computedAverageMonomialTrace p K d a r t f (num m.val) c
    let p' := termValue p e
    let v := termValue (val p D) e
    let u := termValue (quo D (pw p (val p D))) e
    let H := termValue h e
    termValue o e < termValue (succ B) e →
      (termValue D e = p'^v*u) ∧ Nat.Coprime p' u ∧ v + termValue c e ≤ H ∧
      ((p' : ℤ)^H ∣ (termValue D e : ℤ) - (decodedPaddedOrbitMinor K d a r t n w e hK).det) ∧
      ((p' : ℤ)^H ∣ (termValue Y e : ℤ) - (termValue W e : ℤ)*decodedIntegralAverageNumerator K d a r t n w e hK m) ∧
      ((p' : ℤ)^(termValue c e) ∣ (u : ℤ)*(termValue X e : ℤ) - ((termValue Y e / p'^v : ℕ) : ℤ)) := by
  intro R B o n w D h Y W X p' v u H live
  let q := termValue (modulus R) e
  let F := ZMod q
  have bound : termValue n e ≤ termValue B e :=
    (holds_le n B e).1 (naturalTerms_sound (Common.monus_le_self (Γ := []) B o) e (by simp))
  have formal := orbit_rank_selected_nonzero (Γ := [lt o (succ B)]) R one K d a r t B Prf.hyp0
  have chosen := naturalTerms_sound formal e (by simp [(holds_lt o (succ B) e).2 live])
  have nonzero : termValue D e ≠ 0 := chosen.2
  have hpos := Nat.pos_of_ne_zero nonzero
  have budget := selected_average_determinant_valuation_budget p K d a r t c n w e hp hK bound hpos
  have hH : H = termValue c e + ((termValue K e)^(termValue d e)).factorial + 1 := by
    change termValue (orbitTraceWorkingPrecision K d c) e = _
    rw [orbitTraceWorkingPrecision, eval_add, eval_succ, factorial, eval_factF, eval_pw, Nat.add_assoc]
  have powRead : q = p'^H := by rw [hH]; exact average_scalar_modulus_reads p K d c e
  have qcast : (q : ℤ) = (p' : ℤ)^H := by rw [powRead, Nat.cast_pow]
  have detRead : (termValue D e : F) = ((decodedPaddedOrbitMinor K d a r t n w e hK).det : F) :=
    average_orbit_candidate_matches_integer p K d a r t c n w e hp.one_lt hK
  have numRead : (termValue Y e : F) = (termValue W e : F)*(decodedIntegralAverageNumerator K d a r t n w e hK m : F) :=
    selected_average_trace_reads_integral_numerator p K d a r t f c n w e hp.one_lt hK m
  have detSigned : (p' : ℤ)^H ∣ (termValue D e : ℤ) - (decodedPaddedOrbitMinor K d a r t n w e hK).det := by
    rw [← qcast, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast, detRead, sub_self]
  have numSigned : (p' : ℤ)^H ∣ (termValue Y e : ℤ) - (termValue W e : ℤ)*decodedIntegralAverageNumerator K d a r t n w e hK m := by
    rw [← qcast, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast,
      Int.cast_mul, Int.cast_natCast, numRead, sub_self]
  have ready := paid_scalar_quotient_matches_cofactor p c D Y e hp hpos
  exact ⟨ready.1, ready.2.1, budget, detSigned, numSigned, ready.2.2⟩

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthAveragePaidTraceReading
