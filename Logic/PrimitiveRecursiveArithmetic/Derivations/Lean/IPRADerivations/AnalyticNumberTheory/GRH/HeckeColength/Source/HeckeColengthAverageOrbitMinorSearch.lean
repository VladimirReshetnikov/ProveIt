import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthAverageSelectedTrace
import IPRADerivations.Foundations.BooleanizationCorollaries

/-! Bounded search for a nonzero selected minor of the generated source
orbit matrix at a prescribed dimension and working precision. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthAverageOrbitMinorSearch

open_ipra exports
open LeanProofs.IPRA.Foundations.BooleanizationCorollaries (first first_found inst2_nf nf)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthAverageMomentWeight (momentProfile subst_momentProfile)
open HeckeColengthAverageSelectedTrace (selectedAverageTraceDenominator subst_selectedAverageTraceDenominator)
open HeckeColengthExponentWords (exponentCount subst_exponentCount)
open HeckeColengthSelectedDeterminant (residueWordVector)
open TerminalRowMultiplicity (subst_digitRows)

set_option autoImplicit false
set_option maxHeartbeats 550000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The number of packed row and column selections of length `n`. -/
def orbitMinorSearchBound (K d n : PTm k) : PTm k :=
  let s := pw K d
  let u := s * exponentCount (momentProfile K d)
  pw s n * pw u n
ipra_subst orbitMinorSearchBound [subst_momentProfile, subst_exponentCount, pw, subst_ap2, PTm.subst_mul]

/-- Decode the selected original tensor rows in little-endian order. -/
def orbitMinorRows (K d n candidate : PTm k) : PTm k :=
  let s := pw K d
  residueWordVector s n (rem candidate (pw s n))
ipra_subst orbitMinorRows [residueWordVector, subst_digitRows, rem, pw, subst_ap2]

/-- Decode the selected original orbit-generator columns. -/
def orbitMinorColumns (K d n candidate : PTm k) : PTm k :=
  let s := pw K d
  let u := s * exponentCount (momentProfile K d)
  residueWordVector u n (quo candidate (pw s n))
ipra_subst orbitMinorColumns [residueWordVector, subst_digitRows, quo, pw, subst_ap2, PTm.subst_mul,
  subst_momentProfile, subst_exponentCount]

/-- Read the determinant of this actual generated candidate, with no
separate determinant word supplied by the search. -/
def orbitMinorCandidateDet (R T K d a r t n candidate : PTm k) : PTm k :=
  selectedAverageTraceDenominator R T K d a r t
    (orbitMinorRows K d n candidate) (orbitMinorColumns K d n candidate) n
ipra_subst orbitMinorCandidateDet [subst_selectedAverageTraceDenominator, subst_orbitMinorRows, subst_orbitMinorColumns]

private def testBit (R T K d a r t n candidate : PTm k) : PTm k :=
  sel (eqb (orbitMinorCandidateDet R T K d a r t n candidate) zero) zero one
ipra_subst testBit [subst_orbitMinorCandidateDet, sel, PTm.subst_add, PTm.subst_mul, PTm.subst_monus,
  subst_eqb, one, ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ]

private def searchData (R T K d a r t n : PTm k) : PTm k := pairVector 7 ![R,T,K,d,a,r,t,n]
ipra_subst searchData [pairVector, subst_pairT]

private def searchBody : PTm 2 :=
  let x := var 1
  testBit (pairVectorField 7 x 0) (pairVectorField 7 x 1) (pairVectorField 7 x 2) (pairVectorField 7 x 3)
    (pairVectorField 7 x 4) (pairVectorField 7 x 5) (pairVectorField 7 x 6) (pairVectorField 7 x 7) (var 0)

private theorem search_body_at (R T K d a r t n candidate : PTm k) :
    Γ ⊢[PRAAx] inst2 searchBody candidate (searchData R T K d a r t n) ≐ testBit R T K d a r t n candidate := by
  simp only [searchBody, inst2, subst_testBit, subst_pairVectorField, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have read (i : Fin 8) : Γ ⊢[PRAAx] pairVectorField 7 (searchData R T K d a r t n) i ≐ ![R,T,K,d,a,r,t,n] i :=
    pairVectorField_eq 7 ![R,T,K,d,a,r,t,n] (.eqRefl _) i
  ipra_congr (testBit (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) : PTm 9)
    with [read 0, read 1, read 2, read 3, read 4, read 5, read 6, read 7, .eqRefl candidate]

/-- Return the first nonzero generated candidate, or the exact search
bound when this dimension has no such minor. -/
def orbitMinorSearch (R T K d a r t n : PTm k) : PTm k :=
  first searchBody (orbitMinorSearchBound K d n) (searchData R T K d a r t n)
ipra_subst orbitMinorSearch [first, Search.mu, subst_ap2, subst_orbitMinorSearchBound, subst_searchData]

/-- A known nonzero bounded candidate makes the actual search succeed. -/
theorem orbit_minor_search_of_nonzero (R T K d a r t n candidate : PTm k)
    (live : Γ ⊢[PRAAx] lt candidate (orbitMinorSearchBound K d n))
    (nonzero : Γ ⊢[PRAAx] neg (orbitMinorCandidateDet R T K d a r t n candidate ≐ zero)) :
    Γ ⊢[PRAAx] lt (orbitMinorSearch R T K d a r t n) (orbitMinorSearchBound K d n) := by
  have hit := (search_body_at R T K d a r t n candidate).eqTrans (sel_zero (eqb_of_ne nonzero))
  have test : Γ ⊢[PRAAx] inst2 (nf searchBody) candidate (searchData R T K d a r t n) ≐ zero := by
    rw [inst2_nf]
    exact (congrMonus (.eqRefl one) hit).eqTrans (monus_self one)
  exact (Search.search_found test live).andE₁

/-- A successful result certifies that the literal selected original
orbit minor is nonzero at the chosen working precision. -/
theorem orbit_minor_search_nonzero (R T K d a r t n : PTm k)
    (found : Γ ⊢[PRAAx] lt (orbitMinorSearch R T K d a r t n) (orbitMinorSearchBound K d n)) :
    Γ ⊢[PRAAx] neg (orbitMinorCandidateDet R T K d a r t n (orbitMinorSearch R T K d a r t n) ≐ zero) := by
  let s := orbitMinorSearch R T K d a r t n
  let D := orbitMinorCandidateDet R T K d a r t n s
  have read := search_body_at (Γ := Γ) R T K d a r t n s
  have bit : Γ ⊢[PRAAx] (inst2 searchBody s (searchData R T K d a r t n) ≐ zero) ⋎
      (inst2 searchBody s (searchData R T K d a r t n) ≐ one) := by
    refine .orE (Common.eqb_zero_or_one D zero) ?_ ?_
    · exact .orI₂ (read.wk.eqTrans (sel_zero Prf.hyp0))
    · exact .orI₁ (read.wk.eqTrans (sel_one Prf.hyp0))
  have oneBit := first_found searchBody bit found
  refine .impI ?_
  let Δ := (D ≐ zero) :: Γ
  have eq : Δ ⊢[PRAAx] D ≐ zero := Prf.hyp0
  exact succ_ne_zero (oneBit.wk.eqSymm.eqTrans (read.wk.eqTrans (sel_one (eqb_of_eq eq))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthAverageOrbitMinorSearch
