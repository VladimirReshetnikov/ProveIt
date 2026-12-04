import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthAverageOrbitRankSearch
import IPRADerivations.Foundations.RuntimePermutationFactorialBound

/-! Select and evaluate the original one-copy trace in the scalar
prime-power residue ring. The destination precision is independent of the
rank and of the valuation of the selected generator determinant. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthAverageComputedTrace

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open LeanProofs.IPRA.Foundations.RuntimePermutationFactorialBound (factorial)
open HeckeColengthAverageOrbitMinorSearch (orbitMinorSearch orbitMinorRows orbitMinorColumns
  orbitMinorSearchBound orbitMinorCandidateDet)
open HeckeColengthAverageOrbitRankSearch (orbitRank orbit_rank_of_nonzero_candidate orbit_rank_selected_nonzero)
open HeckeColengthAverageSelectedTrace (selectedAverageTraceDenominator selectedAverageTraceNumerator
  selectedAverageTraceQuotient selected_average_trace_quotient_reads)
open HeckeColengthPackedMinor (residuePacket modulus width unitWord)

set_option autoImplicit false
set_option maxHeartbeats 430000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- Pay the largest possible incidence determinant valuation above the
requested destination precision. -/
def orbitTraceWorkingPrecision (K d c : PTm k) : PTm k := c + succ (factorial (pw K d))

/-- All monomial orbit data and weights are scalar. Use the rank-one
basis with unit coordinate one at the single working precision. -/
def orbitTraceScalarPacket (p K d c : PTm k) : PTm k :=
  residuePacket (pw p (orbitTraceWorkingPrecision K d c)) one zero zero one

theorem orbit_trace_scalar_packet_fields (p K d c : PTm k) :
    let R := orbitTraceScalarPacket p K d c
    Γ ⊢[PRAAx] (modulus R ≐ pw p (orbitTraceWorkingPrecision K d c)) ⋏ (width R ≐ one) ⋏ (unitWord R ≐ one) := by
  intro R
  let q := pw p (orbitTraceWorkingPrecision K d c)
  have head := fst_pair (Γ := Γ) (pairT q one) (pairT zero (pairT zero one))
  have tail := snd_pair (Γ := Γ) (pairT q one) (pairT zero (pairT zero one))
  exact .andI head.fstE (.andI head.sndE tail.sndE.sndE)

/-- The search-chosen actual rows and columns are used directly in the
one-copy trace quotient at the destination precision. -/
def computedAverageMonomialTrace (p K d a r t f m c : PTm k) : PTm k :=
  let h := orbitTraceWorkingPrecision K d c
  let R := orbitTraceScalarPacket p K d c
  let n := orbitRank R one K d a r t (pw K d)
  let w := orbitMinorSearch R one K d a r t n
  let rows := orbitMinorRows K d n w
  let cols := orbitMinorColumns K d n w
  selectedAverageTraceQuotient R one K d a r t p h f m rows cols n zero c

/-- A source witness of any bounded size certifies a live, nonzero
selected minor for the computed trace, at least as large as that witness. -/
theorem computed_average_trace_selection (p K d a r t c n w : PTm k)
    (hSize : Γ ⊢[PRAAx] le n (pw K d))
    (hWord : Γ ⊢[PRAAx] lt w (orbitMinorSearchBound K d n)) :
    let R := orbitTraceScalarPacket p K d c
    let m := orbitRank R one K d a r t (pw K d)
    let s := orbitMinorSearch R one K d a r t m
    (Γ ⊢[PRAAx] neg (orbitMinorCandidateDet R one K d a r t n w ≐ zero)) →
    (Γ ⊢[PRAAx] (le n m) ⋏ (lt s (orbitMinorSearchBound K d m)) ⋏
      (neg (orbitMinorCandidateDet R one K d a r t m s ≐ zero))) := by
  intro R m s witness
  have reach := orbit_rank_of_nonzero_candidate R one K d a r t (pw K d) n w hSize hWord witness
  exact .andI reach.andE₂ (orbit_rank_selected_nonzero R one K d a r t (pw K d) reach.andE₁)

/-- Recover the original trace when the generated determinant numerator
pays its computed denominator at the required prime precision. -/
theorem computed_average_trace_reads (p K d a r t f m c X : PTm k)
    (hp : Γ ⊢[PRAAx] prime p) :
    let h := orbitTraceWorkingPrecision K d c
    let R := orbitTraceScalarPacket p K d c
    let n := orbitRank R one K d a r t (pw K d)
    let w := orbitMinorSearch R one K d a r t n
    let rows := orbitMinorRows K d n w
    let cols := orbitMinorColumns K d n w
    let D := selectedAverageTraceDenominator R one K d a r t rows cols n
    let Y := selectedAverageTraceNumerator R one K d a r t p h f m rows cols n zero
    let q := pw p (val p D) * pw p c
    (Γ ⊢[PRAAx] neg (D ≐ zero)) → (Γ ⊢[PRAAx] rem (D*X) q ≐ rem Y q) →
    (Γ ⊢[PRAAx] computedAverageMonomialTrace p K d a r t f m c ≐ rem X (pw p c)) := by
  intro h R n w rows cols D Y q hd pay
  have positive : Γ ⊢[PRAAx] D ≐ succ (pred D) := by
    refine .orE (zero_or_succ D) ?_ Prf.hyp0
    exact .botE _ (hd.wk.impE Prf.hyp0)
  exact selected_average_trace_quotient_reads R one K d a r t p h f m rows cols n zero c X hp positive pay

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthAverageComputedTrace
