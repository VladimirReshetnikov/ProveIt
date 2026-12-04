import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorPoleCorrection
import IPRADerivations.Analysis.Euler.Integration.Incomplete.IntegerValues.GaussianEulerIncompleteFactorialDenominator
import IPRADerivations.Analysis.Euler.Integration.Decay.Damping.GaussianEulerWeightedHalfDecay
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Convolution.Multiplicative

/-! An aligned cutoff uses the same fresh-prime split for the finite
pole correction as for the finite principal head. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalPoleAligned

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (phi_ppow)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (phi_mul_at)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (gcd_comm_one)
open GaussianRationalHorner (qadd qmul positive_product)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qone)
open GaussianRationalMetric (qsub)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianDominantPairAlgebra (radiusPoint radius_congr radius_multiply)
open GaussianEulerIncompleteFactorialDenominator (radius_add_same)
open GaussianEulerWeightedHalfDecay (radius_rescale)
open GaussianRationalCoefficientScaling (qmul_add)
open RawExponentTableProgram (totientT)
open PrincipalTaylorPoleCorrection (mean boundaryValue)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem prime_totient (p : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] totientT p ≐ monus p one := by
  have e : Γ ⊢[PRAAx] phi p ≐ phi (pw p one) := by
    ipra_congr (phi (var 0) : PTm 1) with [(Common.pw_one p).eqSymm]
  exact e.eqTrans ((phi_ppow hp zero).eqTrans
    ((congrMul (pw_zero p) (.eqRefl _)).eqTrans (one_mul _)))

/-- The principal residue density at the old modulus equals the new
density plus the density of the positive multiples of the fresh prime. -/
theorem mean_decomposition (q p : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (hp : Γ ⊢[PRAAx] prime p) (hnew : Γ ⊢[PRAAx] neg (dvd p q)) :
    Γ ⊢[PRAAx] mean q ≐ qadd (mean (q*p)) (qmul (mean q) (radiusPoint one p)) := by
  let U := totientT q
  let V := U*monus p one
  let Q := q*p
  have hqp := Common.one_le_of_pos hq
  have hpp := prime_eq_succ_pred hp
  have hp1 := Common.one_le_of_pos hpp
  have hQ : Γ ⊢[PRAAx] le one Q := positive_product _ _ hqp hp1
  have newDensity : Γ ⊢[PRAAx] mean Q ≐ radiusPoint V Q :=
    radius_congr ((phi_mul_at hq hpp (gcd_comm_one hq (gcd_prime hp hnew))).eqTrans
      (congrMul (.eqRefl U) (prime_totient p hp))) (.eqRefl Q)
  have removedDensity : Γ ⊢[PRAAx] qmul (mean q) (radiusPoint one p) ≐ radiusPoint U Q :=
    (radius_multiply U q one p hqp hp1).eqTrans (radius_congr (Common.mul_one_right U) (.eqRefl Q))
  have e : Γ ⊢[PRAAx] V+U ≐ U*p :=
    (by dsimp only [V]; ipra_ring : Γ ⊢[PRAAx] V+U ≐ U*(one+monus p one)).eqTrans
      (congrMul (.eqRefl U) (eq_add_of_le hp1).eqSymm)
  exact (radius_rescale U q p hqp hp1).eqSymm.eqTrans ((radius_congr e.eqSymm (.eqRefl _)).eqTrans
    ((radius_add_same V U Q hQ).eqSymm.eqTrans (qadd_congr newDensity.eqSymm removedDensity.eqSymm)))

private theorem move_factor (a b c : PTm n) :
    Γ ⊢[PRAAx] qmul a (qmul b c) ≐ qmul b (qmul a c) :=
  (qmul_associative _ _ _).eqSymm.eqTrans
    ((qmul_congr (qmul_commutative _ _) (.eqRefl _)).eqTrans (qmul_associative _ _ _))

/-- At an aligned cutoff, a common multiplicative weight makes the
pole correction satisfy the exact fresh-prime Euler relation. -/
theorem aligned_boundary (q p L x y w : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hp : Γ ⊢[PRAAx] prime p)
    (hnew : Γ ⊢[PRAAx] neg (dvd p q)) (hw : Γ ⊢[PRAAx] x ≐ qmul w y) :
    Γ ⊢[PRAAx] boundaryValue q (p*L) x ≐
      qadd (boundaryValue (q*p) (p*L) x) (qmul w (boundaryValue q L y)) := by
  let F := radiusPoint one p
  let X := radiusPoint (p*L) one
  let Y := radiusPoint L one
  let mu := mean q
  have hp1 := Common.one_le_of_pos (prime_eq_succ_pred hp)
  have scale : Γ ⊢[PRAAx] qmul F X ≐ Y :=
    (radius_multiply one p (p*L) one hp1 (le_refl _)).eqTrans
      ((radius_congr ((one_mul _).eqTrans (mul_comm p L))
        ((Common.mul_one_right p).eqTrans (one_mul p).eqSymm)).eqTrans
        (radius_rescale L one p (le_refl _) hp1))
  have part : Γ ⊢[PRAAx] qmul (qmul mu F) (qmul X x) ≐ qmul w (boundaryValue q L y) :=
    (qmul_associative _ _ _).eqTrans
      ((qmul_congr (.eqRefl mu) ((qmul_associative _ _ _).eqSymm.eqTrans (qmul_congr scale hw))).eqTrans
        ((qmul_congr (.eqRefl mu) (move_factor Y w y)).eqTrans (move_factor mu w (qmul Y y))))
  have density := mean_decomposition q p hq hp hnew
  have distr : Γ ⊢[PRAAx] qmul (qadd (mean (q*p)) (qmul mu F)) (qmul X x) ≐
      qadd (qmul (mean (q*p)) (qmul X x)) (qmul (qmul mu F) (qmul X x)) :=
    (qmul_commutative _ _).eqTrans ((qmul_add _ _ _).eqTrans
      (qadd_congr (qmul_commutative _ _) (qmul_commutative _ _)))
  exact (qmul_congr density (.eqRefl _)).eqTrans (distr.eqTrans (qadd_congr (.eqRefl _) part))

/-- Finite regularized value from the uncorrected head and the boundary
power sample at its cutoff. -/
def correctedValue (q N z H x : PTm n) : PTm n :=
  qadd (qmul (qsub z qone) H) (boundaryValue q N x)

/-- An exact aligned split of the finite Dirichlet head and its boundary
weight gives the same split of the entire regularized expression. -/
theorem aligned_regularized (q p L z H I S x y w : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hp : Γ ⊢[PRAAx] prime p)
    (hnew : Γ ⊢[PRAAx] neg (dvd p q)) (hw : Γ ⊢[PRAAx] x ≐ qmul w y)
    (hH : Γ ⊢[PRAAx] H ≐ qadd I (qmul w S)) :
    Γ ⊢[PRAAx] correctedValue q (p*L) z H x ≐
      qadd (correctedValue (q*p) (p*L) z I x) (qmul w (correctedValue q L z S y)) := by
  let A := qsub z qone
  have cut := aligned_boundary q p L x y w hq hp hnew hw
  have head : Γ ⊢[PRAAx] qmul A H ≐ qadd (qmul A I) (qmul w (qmul A S)) :=
    (qmul_congr (.eqRefl _) hH).eqTrans ((qmul_add _ _ _).eqTrans
      (qadd_congr (.eqRefl _) (move_factor A w S)))
  exact (qadd_congr head cut).eqTrans ((GaussianRationalFiniteSum.add_shuffle _ _ _ _).eqTrans
    (qadd_congr (.eqRefl _) (qmul_add _ _ _).eqSymm))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalPoleAligned
