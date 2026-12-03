import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianRationalRamifiedPrimeNorm
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianSplitRootLift

/-!
# Compute the weighted Gaussian charge at every rational prime

At two use the ramified correction. At an inert prime use twice the
coordinate valuation. At a split prime compute a root of minus one
at the exact cutoff and add the two resulting factor valuations.
The branch is chosen from the actual prime's parity bits.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalPrimeCharges

open_ipra
open GaussianRationalMetric (qnormSq)
open GaussianRationalHorner (canonical qzero)
open GaussianSplitRootLift (splitRoot split_root_at_precision)
open GaussianRationalSplitPrimeNorm (leftValuation rightValuation)
open RationalPrimeValuation (value nonzero)
open RationalSupMetric (numeratorOf denominatorOf)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def pick (b : PTm n) (x y : ZT n) : ZT n := ⟨sel b x.pos y.pos,sel b x.neg y.neg⟩

private theorem pick_zero {b : PTm n} (x y : ZT n) (h : Γ ⊢[PRAAx] b ≐ zero) :
    ZT.toZ Γ (pick b x y) = ZT.toZ Γ y := by
  have p : Γ ⊢[PRAAx] sel b x.pos y.pos ≐ y.pos := sel_zero h
  have q : Γ ⊢[PRAAx] sel b x.neg y.neg ≐ y.neg := sel_zero h
  simp only [ZT.toZ,pick,natEq p,natEq q]

private theorem pick_one {b : PTm n} (x y : ZT n) (h : Γ ⊢[PRAAx] b ≐ one) :
    ZT.toZ Γ (pick b x y) = ZT.toZ Γ x := by
  have p : Γ ⊢[PRAAx] sel b x.pos y.pos ≐ x.pos := sel_one h
  have q : Γ ⊢[PRAAx] sel b x.neg y.neg ≐ x.neg := sel_one h
  simp only [ZT.toZ,pick,natEq p,natEq q]

/-- The sum of the local Gaussian charges with their residue degrees. -/
def computedValuation (p q : PTm n) : ZT n :=
  let r := splitRoot p q
  pick (par p)
    (pick (par (half p)) (ZT.ofNat two * GaussianRationalInertPrimeNorm.coefficientValuation p q)
      (leftValuation p q r + rightValuation p q r))
    (GaussianRationalRamifiedPrimeNorm.coefficientValuation q)

private theorem even_prime_is_two (p : PTm n) (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] par p ≐ zero) :
    Γ ⊢[PRAAx] p ≐ two := by
  have e := (half_par p).eqTrans ((congrAdd (.eqRefl _) h).eqTrans (add_zero _))
  have d := dvd_of_eq (d' := one) e
  have no : Γ ⊢[PRAAx] le two two ⟶ lt two p ⟶ neg (dvd two p) := by
    ipra_simpa_inst [Fm.subst_imp,Fm.subst_eq,subst_le,subst_lt,subst_neg,dvd,rem,subst_ap2,PTm.subst_succ,PTm.subst_zero] using hp.andE₂.allE two
  exact .orE (lt_or_eq_of_le hp.andE₁)
    (.botE _ (.impE (.impE (.impE no.wk (le_refl two)) Prf.hyp0) d.wk)) Prf.hyp0.eqSymm

private theorem value_at_equal_prime {p r z : PTm n} (h : Γ ⊢[PRAAx] p ≐ r) :
    ZT.toZ Γ (value p z) = ZT.toZ Γ (value r z) := by
  have p' : Γ ⊢[PRAAx] val p (zabs (numeratorOf z)) ≐ val r (zabs (numeratorOf z)) := by
    ipra_congr (val (var 0) (var 1) : PTm 2) with [h,.eqRefl (zabs (numeratorOf z))]
      using [AnalyticNumberTheory.FactorVector.subst_val]
  have q' : Γ ⊢[PRAAx] val p (denominatorOf z) ≐ val r (denominatorOf z) := by
    ipra_congr (val (var 0) (var 1) : PTm 2) with [h,.eqRefl (denominatorOf z)]
      using [AnalyticNumberTheory.FactorVector.subst_val]
  simp only [value,ZT.toZ,natEq p',natEq q']

theorem squared_norm_valuation (p q : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hc : Γ ⊢[PRAAx] canonical q) (hn : Γ ⊢[PRAAx] neg (q ≐ qzero)) :
    Γ ⊢[PRAAx] nonzero (qnormSq q) ⋏ ZT.eq (value p (qnormSq q)) (computedValuation p q) := by
  let r := splitRoot p q
  refine .orE (par_cases p) ?_ ?_
  · let Δ := (par p ≐ zero) :: Γ
    have ho : Δ ⊢[PRAAx] par p ≐ zero := Prf.hyp0
    have h₂ := even_prime_is_two p hp.wk ho
    have v := GaussianRationalRamifiedPrimeNorm.squared_norm_valuation (Γ := Δ) q hc.wk hn.wk
    refine .andI v.andE₁ (ZT.derive ?_)
    rw [value_at_equal_prime h₂, ZT.toZ_eq v.andE₂, computedValuation, pick_zero _ _ ho]
  · let Δ := (par p ≐ one) :: Γ
    have ho : Δ ⊢[PRAAx] par p ≐ one := Prf.hyp0
    refine .orE (par_cases (half p)) ?_ ?_
    · let Θ := (par (half p) ≐ zero) :: Δ
      have he : Θ ⊢[PRAAx] par (half p) ≐ zero := Prf.hyp0
      have hrt := split_root_at_precision p q hp.wk.wk ho.wk he
      have v := GaussianRationalSplitPrimeNorm.squared_norm_valuation p q r hp.wk.wk hc.wk.wk hn.wk.wk hrt
      refine .andI v.andE₁ (ZT.derive ?_)
      rw [ZT.toZ_eq v.andE₂, computedValuation, pick_one _ _ ho.wk, pick_zero _ _ he]
    · let Θ := (par (half p) ≐ one) :: Δ
      have hi : Θ ⊢[PRAAx] par (half p) ≐ one := Prf.hyp0
      have v := GaussianRationalInertPrimeNorm.squared_norm_valuation p q hp.wk.wk ho.wk hi hc.wk.wk hn.wk.wk
      refine .andI v.andE₁ (ZT.derive ?_)
      rw [ZT.toZ_eq v.andE₂, computedValuation, pick_one _ _ ho.wk, pick_one _ _ hi]

theorem squared_norm_valuation_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 2
    (prime (var 0) ⟶ canonical (var 1) ⟶ neg (var 1 ≐ qzero) ⟶ nonzero (qnormSq (var 1)) ⋏
      ZT.eq (value (var 0) (qnormSq (var 1))) (computedValuation (var 0) (var 1))) :=
  closeUniv 2 (.impI (.impI (.impI (squared_norm_valuation _ _ Prf.hyp1.wk Prf.hyp1 Prf.hyp0))))

end LeanProofs.IPRA.Analysis.GaussianRationalPrimeCharges
