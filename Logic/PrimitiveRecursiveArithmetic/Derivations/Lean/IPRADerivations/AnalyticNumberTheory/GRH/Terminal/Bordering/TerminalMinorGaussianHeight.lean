import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Bordering.TerminalMinorRamifiedPrimeValuation
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianRationalPrimeCharges
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.RationalPrimeProductHeight

/-!
# Finite height from the actual Gaussian minor and its computed charges

Read the computed ramified, inert and split contributions on the
original nonzero retained minor. Use a finite table of upper charge
bounds and the cleared archimedean inequality. No local profile or
prime-power root certificate is a premise of the resulting comparison.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalMinorGaussianHeight

open_ipra
open TerminalMinorInertPrimeValuation (retainedMinor)
open TerminalRowMinorSupport (minorSupportBit minor_support_reflection)
open LeanProofs.IPRA.Analysis
open GaussianRationalPrimeCharges (computedValuation squared_norm_valuation)
open GaussianRationalHorner (canonical qzero)
open GaussianScalarDeterminant (scalar_det_canonical)
open GaussianRationalMetric (qnormSq subst_qnormSq)
open RationalPrimeValuation (value nonzero)
open RationalScalarPowerGaussianEmbedding (power)
open RationalSupMetric (numeratorOf denominatorOf)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (prime_two)
open LeanProofs.IPRA.AnalyticNumberTheory.RationalPrimeProductHeight
  (signedCap signedBounds signed_rational_height powerCaps numeratorProduct denominatorProduct)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem retained_minor_valuation (A b N j p : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hs : Γ ⊢[PRAAx] minorSupportBit A b N j ≐ one) :
    let q := retainedMinor A b N j
    Γ ⊢[PRAAx] nonzero (qnormSq q) ⋏ ZT.eq (value p (qnormSq q)) (computedValuation p q) :=
  squared_norm_valuation p (retainedMinor A b N j) hp (scalar_det_canonical _ _)
    ((minor_support_reflection A b N j).iffMp hs).andE₂

theorem retained_minor_valuation_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5
    (prime (var 4) ⟶ minorSupportBit (var 0) (var 1) (var 2) (var 3) ≐ one ⟶
      let q := retainedMinor (var 0) (var 1) (var 2) (var 3)
      nonzero (qnormSq q) ⋏ ZT.eq (value (var 4) (qnormSq q)) (computedValuation (var 4) q)) :=
  closeUniv 5 (.impI (.impI (retained_minor_valuation _ _ _ _ _ Prf.hyp1 Prf.hyp0)))

/-- The bound reads the calculated residue-weighted valuation. Its
upper exponent uses the degree two of the Gaussian coefficient field. -/
def chargeBounds (q T C S : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift C) ⟶ prime (var 0) ⟶
    zle (- (ZT.ofNat (Syn.shift S) * computedValuation (var 0) (Syn.shift q)))
      (ZT.ofNat two * signedCap (Syn.shift T) (var 0)))

private theorem signed_bounds_of_charge_bounds (q T C S : PTm n)
    (hc : Γ ⊢[PRAAx] canonical q) (hn : Γ ⊢[PRAAx] neg (q ≐ qzero))
    (h : Γ ⊢[PRAAx] chargeBounds q T C S) :
    Γ ⊢[PRAAx] signedBounds T C (qnormSq q) S two := by
  refine .allI (.impI (.impI ?_))
  let p : PTm (n+1) := var 0
  let q' := Syn.shift q
  let T' := Syn.shift T
  let S' := Syn.shift S
  let Δ := prime p :: lt p (Syn.shift C) :: Γ.map Fm.shift
  have hc' : Δ ⊢[PRAAx] canonical q' := by
    simpa only [Δ,q',Fm.shift,Syn.shift,GaussianRationalHorner.subst_canonical] using hc.shift.wk.wk
  have hn' : Δ ⊢[PRAAx] neg (q' ≐ qzero) := by
    simpa only [Δ,q',Fm.shift,Syn.shift,subst_neg,Fm.subst_eq,GaussianRationalHorner.subst_qzero] using hn.shift.wk.wk
  have he := ZT.toZ_eq (squared_norm_valuation p q' (Prf.hyp0 : Δ ⊢[PRAAx] prime p) hc' hn').andE₂
  let a := -(ZT.ofNat S' * computedValuation p q')
  let b := ZT.ofNat two * signedCap T' p
  have hb : Δ ⊢[PRAAx] zle a b := .impE (.impE h.allOpen.wk.wk Prf.hyp1) Prf.hyp0
  have hc : Δ ⊢[PRAAx] zle (- (ZT.ofNat S' * value p (qnormSq q'))) b := by
    apply zle_of_toZ (monus (b.pos+a.neg) (a.pos+b.neg))
    rw [ZT.toZ_neg, ZT.toZ_mul, he, ← ZT.toZ_mul, ← ZT.toZ_neg]
    exact zle_toZ hb
  simpa only [Δ,p,q',T',S',b,Syn.shift,subst_qnormSq,PTm.subst_succ,PTm.subst_zero] using hc

/-- The original retained minor supplies one squared norm throughout
both sides of the finite height comparison. -/
theorem retained_minor_finite_height (A b N j T C S U V : PTm n)
    (hs : Γ ⊢[PRAAx] minorSupportBit A b N j ≐ one)
    (hc : Γ ⊢[PRAAx] lt (denominatorOf (power (qnormSq (retainedMinor A b N j)) S)) C)
    (hb : Γ ⊢[PRAAx] chargeBounds (retainedMinor A b N j) T C S)
    (ha : Γ ⊢[PRAAx] le (V * zabs (numeratorOf (power (qnormSq (retainedMinor A b N j)) S)))
      (U * denominatorOf (power (qnormSq (retainedMinor A b N j)) S))) :
    Γ ⊢[PRAAx] le (V * denominatorProduct (powerCaps T C two) C)
      (U * numeratorProduct (powerCaps T C two) C) := by
  have h := (retained_minor_valuation A b N j two prime_two hs).andE₁
  have nz := ((minor_support_reflection A b N j).iffMp hs).andE₂
  exact signed_rational_height _ _ _ _ _ _ _ h hc
    (signed_bounds_of_charge_bounds _ _ _ _ (scalar_det_canonical _ _) nz hb) ha

theorem retained_minor_finite_height_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 9
    (minorSupportBit (var 0) (var 1) (var 2) (var 3) ≐ one ⟶
      let q := retainedMinor (var 0) (var 1) (var 2) (var 3)
      lt (denominatorOf (power (qnormSq q) (var 6))) (var 5) ⟶
      chargeBounds q (var 4) (var 5) (var 6) ⟶
      le (var 8 * zabs (numeratorOf (power (qnormSq q) (var 6))))
        (var 7 * denominatorOf (power (qnormSq q) (var 6))) ⟶
      le (var 8 * denominatorProduct (powerCaps (var 4) (var 5) two) (var 5))
        (var 7 * numeratorProduct (powerCaps (var 4) (var 5) two) (var 5))) :=
  closeUniv 9 (.impI (.impI (.impI (.impI (retained_minor_finite_height _ _ _ _ _ _ _ _ _
    Prf.hyp1.wk.wk Prf.hyp1.wk Prf.hyp1 Prf.hyp0)))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalMinorGaussianHeight
