import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicBalancedPlaceProfile
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.RationalPrimeProductHeight

/-!
# A finite height comparison for the actual coefficient norm

Use one place table and two integral inverse certificates for each
retained rational prime. The balanced diagonal entries are computed
from the place table. A common supplied degree is checked for each
table, and its weighted signed local bound feeds the rational product
formula at the same norm and common power.

The comparison uses a finite cutoff covering the denominator of that
power, together with a cleared archimedean upper bound.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMonicFiniteHeight

open_ipra
open RationalMonicScalarNorm (norm multiplicationMatrix)
open RationalMonicPlaceBudget (degree exponent localBound norm_place_budget)
open RationalMonicBalancedPlaceProfile (profile positiveRamification profile_exponent_sum)
open RationalMonicPlaceProfile (profileCheck exponentSum)
open RationalMonicPlaceIntegralCertificate (unitCertificate)
open RationalPrimeValuation (value nonzero)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalScalarPowerGaussianEmbedding (power subst_power)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.RationalPrimeProductHeight
  (signedCap signedBounds signed_rational_height powerCaps numeratorProduct denominatorProduct)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem sum_degree_congr (E : PTm n) {d m : PTm n} (h : Γ ⊢[PRAAx] d ≐ m) :
    Γ ⊢[PRAAx] ZT.eq (exponentSum E d) (exponentSum E m) := by
  have a := congrAp2 (sumF RationalMonicPlaceProfile.exponentBody.pos) h (.eqRefl E)
  have b := congrAp2 (sumF RationalMonicPlaceProfile.exponentBody.neg) h (.eqRefl E)
  exact (congrAdd a (.eqRefl _)).eqTrans (congrAdd (.eqRefl _) b.eqSymm)

private theorem switch_right {a b c : ZT n} (h : Γ ⊢[PRAAx] zle a (b * c)) :
    Γ ⊢[PRAAx] zle a (c * b) := by
  apply zle_of_toZ (monus ((b*c).pos + a.neg) (a.pos + (b*c).neg))
  rw [ZT.toZ_mul,_root_.mul_comm (ZT.toZ Γ c),← ZT.toZ_mul]
  exact zle_toZ h

/-- A place record has two matrices with their respective inverses,
followed by the count and sequence of its local rows. -/
def placeCertificate (F G W p S m : PTm n) (B : ZT n) : Fm PTm n :=
  let A := fstT W
  let W := sndT W
  let A' := fstT W
  let W := sndT W
  let C := fstT W
  let W := sndT W
  let C' := fstT W
  let W := sndT W
  let N := fstT W
  let L := sndT W
  (degree L N ≐ m) ⋏ unitCertificate p A A' m ⋏ unitCertificate p C C' m ⋏
    (profileCheck (multiplicationMatrix F G m) A C p (profile L N) m ≐ one) ⋏
    positiveRamification L N ⋏ localBound L N S B

private theorem place_certificate_sound (F G W p S m : PTm n) (B : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] placeCertificate F G W p S m B) :
    Γ ⊢[PRAAx] zle (- (ZT.ofNat S * value p (norm F G m))) (ZT.ofNat m * B) := by
  let tail := sndT (sndT (sndT (sndT W)))
  let N := fstT tail
  let L := sndT tail
  have ht : Γ ⊢[PRAAx] degree L N ≐ m := h.andE₁
  have hpos : Γ ⊢[PRAAx] positiveRamification L N :=
    h.andE₂.andE₂.andE₂.andE₂.andE₁
  have he := profile_exponent_sum L N hpos
  have sumEq := sum_degree_congr (profile L N) ht
  have joined : Γ ⊢[PRAAx] ZT.eq (exponent L N) (exponentSum (profile L N) m) :=
    ZT.derive ((ZT.toZ_eq he).trans (ZT.toZ_eq sumEq))
  exact switch_right (norm_place_budget _ _ _ _ _ _ _ (profile L N) L N S m B hp h.andE₂.andE₁
    h.andE₂.andE₂.andE₁ h.andE₂.andE₂.andE₂.andE₁ ht joined h.andE₂.andE₂.andE₂.andE₂.andE₂)

def primeCertificates (F G T W N S m : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    placeCertificate (Syn.shift F) (Syn.shift G) (entry (Syn.shift W) (var 0)) (var 0)
      (Syn.shift S) (Syn.shift m) (signedCap (Syn.shift T) (var 0)))

/-- Aggregate the checked local place presentations and the supplied
archimedean upper bound on the actual rational power of the monic norm. -/
theorem norm_finite_height (F G T W N S m A B : PTm n)
    (hx : Γ ⊢[PRAAx] nonzero (norm F G m))
    (hc : Γ ⊢[PRAAx] lt (denominatorOf (power (norm F G m) S)) N)
    (hl : Γ ⊢[PRAAx] primeCertificates F G T W N S m)
    (ha : Γ ⊢[PRAAx] le (B * zabs (numeratorOf (power (norm F G m) S)))
      (A * denominatorOf (power (norm F G m) S))) :
    Γ ⊢[PRAAx] le (B * denominatorProduct (powerCaps T N m) N)
      (A * numeratorProduct (powerCaps T N m) N) := by
  apply signed_rational_height _ _ _ _ _ _ _ hx hc ?_ ha
  refine .allI (.impI (.impI ?_))
  let p : PTm (n+1) := var 0
  let Δ := prime p :: lt p (Syn.shift N) :: Γ.map Fm.shift
  have h : Δ ⊢[PRAAx] placeCertificate (Syn.shift F) (Syn.shift G) (entry (Syn.shift W) p) p
      (Syn.shift S) (Syn.shift m) (signedCap (Syn.shift T) p) := .impE (.impE hl.allOpen.wk.wk Prf.hyp1) Prf.hyp0
  simpa only [Δ,p,Syn.shift,RationalMonicScalarNorm.subst_norm] using
    place_certificate_sound _ _ _ _ _ _ _ Prf.hyp0 h

theorem norm_finite_height_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 9
    (nonzero (norm (var 0) (var 1) (var 6)) ⟶
      lt (denominatorOf (power (norm (var 0) (var 1) (var 6)) (var 5))) (var 4) ⟶
      primeCertificates (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) ⟶
      le (var 8 * zabs (numeratorOf (power (norm (var 0) (var 1) (var 6)) (var 5))))
        (var 7 * denominatorOf (power (norm (var 0) (var 1) (var 6)) (var 5))) ⟶
      le (var 8 * denominatorProduct (powerCaps (var 2) (var 4) (var 6)) (var 4))
        (var 7 * numeratorProduct (powerCaps (var 2) (var 4) (var 6)) (var 4))) :=
  closeUniv 9 (.impI (.impI (.impI (.impI (norm_finite_height _ _ _ _ _ _ _ _ _
    Prf.hyp1.wk.wk Prf.hyp1.wk Prf.hyp1 Prf.hyp0)))))

end LeanProofs.IPRA.Analysis.RationalMonicFiniteHeight
