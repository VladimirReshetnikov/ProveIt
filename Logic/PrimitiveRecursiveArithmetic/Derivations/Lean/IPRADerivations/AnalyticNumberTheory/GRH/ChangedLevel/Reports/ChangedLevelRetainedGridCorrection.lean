import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.ChangedLevelPrimeProduct
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.ChangedLevelPrimePrefix
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.LocalEulerObservationTable
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Gaussian.GaussianEulerCorrectionUnitSamples

/-!
# The prime chain reads the actual retained grid correction

At a prime dividing the source modulus the original character
observation is exactly zero. The unit cap preserves that zero.
Thus the shared grid table meets the exact product-reindexing premise.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelRetainedGridCorrection

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.EulerProduct (inst2_e)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (isP isP_01 prime_of_isP)
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul (not_dvd_one)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self' gcd_greatest' eq_of_dvd' pos_of_eq_mul)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel_one sel_zero)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open ChangedLevelPrimeMask (mask)
open ChangedLevelPrimeProduct (chainProduct chain_product_eq_correction)
open GaussianEulerCorrection (correction)
open GaussianEulerCorrectionUnitSamples (unitSample unitSamples unitCorrection unit_samples_at)
open GaussianRationalHorner (qzero)
open GaussianRationalMetric (checker_boolean)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left)
open GeneratedExponentTables (count)
open LocalEulerObservationTable (retainedTable retainedTable_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem source_mask_nonunit (p q : PTm n) (h : Γ ⊢[PRAAx] mask p q ≐ one) :
    Γ ⊢[PRAAx] neg (gcd p q ≐ one) := by
  have pct : Γ ⊢[PRAAx] isP p*eqb (rem q p) zero ≐ one := by
    simpa only [mask,inst2_e] using h
  have hp : Γ ⊢[PRAAx] isP p ≐ one := by
    refine .orE (isP_01 p) ?_ Prf.hyp0
    exact succ_ne_zero' _ (pct.wk.eqSymm.eqTrans (mul_eq_zero_of_left Prf.hyp0))
  have prime := prime_of_isP hp
  have pp := Common.pos_of_two_le prime.andE₁
  have div : Γ ⊢[PRAAx] dvd p q :=
    Common.eq_of_eqb (((congrMul hp (.eqRefl (eqb (rem q p) zero))).eqTrans (one_mul _)).eqSymm.eqTrans pct)
  have g := gcd_greatest' pp (dvd_self' pp) div
  exact .impI (.impE (not_dvd_one prime.andE₁.wk) (dvd_congr Prf.hyp0 g.wk))

theorem retained_entry_zero (q a s Q S H i j p : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ha : Γ ⊢[PRAAx] lt a (count q))
    (hp : Γ ⊢[PRAAx] lt p (succ Q)) (hon : Γ ⊢[PRAAx] mask p q ≐ one) :
    Γ ⊢[PRAAx] entry (retainedTable q a s Q S H i j) p ≐ qzero := by
  have e := ChangedLevelPrimePrefix.source_sample_zero q a (s+two) p hq ha (source_mask_nonunit p q hon)
  exact (retainedTable_entry q a s Q S H i j p hp).eqTrans
    ((qmul_congr e (.eqRefl (LocalEulerObservation.exponential p s S H i j))).eqTrans (qmul_zero_left _))

theorem unit_retained_entry_zero (q a s Q S H i j p : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ha : Γ ⊢[PRAAx] lt a (count q))
    (hp : Γ ⊢[PRAAx] lt p (succ Q)) (hon : Γ ⊢[PRAAx] mask p q ≐ one) :
    Γ ⊢[PRAAx] entry (unitSamples Q (retainedTable q a s Q S H i j)) p ≐ qzero := by
  let T := retainedTable q a s Q S H i j
  let z := entry T p
  have hz := retained_entry_zero q a s Q S H i j p hq ha hp hon
  refine (unit_samples_at Q T p hp).eqTrans ?_
  exact .orE (checker_boolean z one one) (sel_zero Prf.hyp0)
    ((sel_one Prf.hyp0).eqTrans hz.wk)

/-- The computed correction at the retained packet and actual grid
vertex is the product of the first-introduction edge factors on the
same unit-capped observation table. -/
theorem retained_unit_correction_as_chain (q Q a s S H i j : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q))
    (hdiv : Γ ⊢[PRAAx] dvd q Q) (ha : Γ ⊢[PRAAx] lt a (count q)) :
    let T := retainedTable q a s Q S H i j
    Γ ⊢[PRAAx] chainProduct q (quo Q q) (unitSamples Q T) ≐ unitCorrection Q T := by
  dsimp only
  let m := quo Q q
  let T := retainedTable q a s Q S H i j
  let Z := unitSamples Q T
  have e := eq_of_dvd' hq hdiv
  have hm := Common.one_le_of_pos (pos_of_eq_mul hQ e)
  have zero : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (succ (q*m))) ⟶
      mask (var 0) (Syn.shift q) ≐ one ⟶ entry (Syn.shift Z) (var 0) ≐ qzero) := by
    refine .allI (.impI (.impI ?_))
    let sh (v : PTm n) := Syn.shift v
    let p : PTm (n+1) := var 0
    let Δ := (mask p (sh q) ≐ one) :: lt p (sh (succ (q*m))) :: Γ.map Fm.shift
    have mhq : Δ ⊢[PRAAx] sh q ≐ succ (pred (sh q)) := (Common.pos_shift hq).wk.wk
    have mha : Δ ⊢[PRAAx] lt (sh a) (count (sh q)) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_lt,GeneratedExponentTables.subst_count] using ha.shift.wk.wk
    have eqShift : Δ ⊢[PRAAx] sh (succ (q*m)) ≐ succ (sh Q) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,Fm.subst_eq,PTm.subst_mul,ConciseIPRA.PTm.subst_succ] using
        (congrSucc e.eqSymm).shift.wk.wk
    have hp : Δ ⊢[PRAAx] lt p (succ (sh Q)) := lt_congr (.eqRefl _) eqShift Prf.hyp1
    simpa only [Δ,sh,p,Z,T,Syn.shift,GaussianEulerCorrectionUnitSamples.subst_unitSamples,
      LocalEulerObservationTable.subst_retainedTable] using
      unit_retained_entry_zero (sh q) (sh a) (sh s) (sh Q) (sh S) (sh H) (sh i) (sh j) p mhq mha hp
        (Prf.hyp0 : Δ ⊢[PRAAx] mask p (sh q) ≐ one)
  have path := chain_product_eq_correction q m Z (Common.one_le_of_pos hq) hm zero
  have target : Γ ⊢[PRAAx] correction (q*m) Z ≐ correction Q Z := by
    ipra_congr (correction (var 0) (var 1) : PTm 2) with [e.eqSymm,.eqRefl Z]
  exact path.eqTrans target

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelRetainedGridCorrection
