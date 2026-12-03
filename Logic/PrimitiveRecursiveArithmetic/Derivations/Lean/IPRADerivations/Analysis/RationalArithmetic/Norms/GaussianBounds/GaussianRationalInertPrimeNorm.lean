import IPRADerivations.DiophantineNumberTheory.TwoSquaresValuation
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalPrimeValuation
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.RootProducts.GaussianRationalFiniteRoots
import IPRADerivations.Foundations.FiniteObservations.MetricKernel
import IPRADerivations.Foundations.GuardedTotalization

/-!
# An exact squared-norm valuation at an inert Gaussian prime

For a rational prime congruent to three modulo four, the squared norm
of a nonzero Gaussian rational has twice the signed valuation read
from its common denominator and the nonzero cleared coordinates.
The coefficient of two is the residue degree of the inert prime.
The proof computes the coefficient valuation directly, without a
supplied diagonal matrix profile.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.Analysis.GaussianRationalInertPrimeNorm

open_ipra
open RationalPrimeValuation (value nonzero value_of_representation)
open GaussianRationalMetric (qnormSq qnormSq_represents)
open GaussianRationalL1 (rawGaussian rawDen raw_represents raw_den_positive)
open GaussianRationalReciprocal (normNumerator)
open GaussianRationalHorner (canonical qzero)
open ComplexLogarithmRemainder (re im normSq normSq_eval)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val cof_eq cof_not_dvd)
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul (val_congr val_mul)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (pos_of_eq_mul)
open LeanProofs.IPRA.DiophantineNumberTheory.TwoSquaresValuation
  (shift_decomp val_of_decomp val_of_decomp' zero_sq_alg dbl)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_ofNat zabs_sq)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open LeanProofs.IPRA.Foundations.FiniteObservations.MetricKernel (meet meet_left meet_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def coordinateExponent (p a b : PTm n) : PTm n :=
  sel (eqb a zero) (val p b) (sel (eqb b zero) (val p a) (meet (val p a) (val p b)))

private theorem nonzero_coord {a : PTm n} (h : Γ ⊢[PRAAx] a ≐ succ (pred a)) :
    Γ ⊢[PRAAx] neg (a ≐ zero) :=
  .impI (succ_ne_zero' _ (a := pred a) (h.wk.eqSymm.eqTrans Prf.hyp0))

private theorem coord_skip_left (p a b : PTm n) (h : Γ ⊢[PRAAx] a ≐ zero) :
    Γ ⊢[PRAAx] coordinateExponent p a b ≐ val p b := sel_one (eqb_of_eq h)

private theorem coord_skip_right (p a b : PTm n) (ha : Γ ⊢[PRAAx] a ≐ succ (pred a)) (h : Γ ⊢[PRAAx] b ≐ zero) :
    Γ ⊢[PRAAx] coordinateExponent p a b ≐ val p a :=
  (sel_zero (eqb_of_ne (nonzero_coord ha))).eqTrans (sel_one (eqb_of_eq h))

private theorem coord_both (p a b : PTm n) (ha : Γ ⊢[PRAAx] a ≐ succ (pred a))
    (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) :
    Γ ⊢[PRAAx] coordinateExponent p a b ≐ meet (val p a) (val p b) :=
  (sel_zero (eqb_of_ne (nonzero_coord ha))).eqTrans (sel_zero (eqb_of_ne (nonzero_coord hb)))

/-- The actual two-square valuation is twice the least nonzero
coordinate valuation. A zero coordinate contributes no candidate. -/
theorem sum_of_squares_valuation (p a b t : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (ho : Γ ⊢[PRAAx] par p ≐ one)
    (hi : Γ ⊢[PRAAx] par (half p) ≐ one)
    (he : Γ ⊢[PRAAx] a*a+b*b ≐ t) (ht : Γ ⊢[PRAAx] t ≐ succ (pred t)) :
    Γ ⊢[PRAAx] val p t ≐ two * coordinateExponent p a b := by
  refine .orE (zero_or_succ a) ?_ ?_
  · have en := zero_sq_alg he.wk Prf.hyp0
    have hb := pos_of_eq_mul ht.wk en.eqSymm
    exact (val_congr p en.eqSymm).eqTrans ((val_mul hp.wk hb hb).eqTrans
      ((dbl (val p b)).eqSymm.eqTrans (congrMul (.eqRefl two) (coord_skip_left p a b Prf.hyp0).eqSymm)))
  · let Δ := (a ≐ succ (pred a)) :: Γ
    have ha : Δ ⊢[PRAAx] a ≐ succ (pred a) := Prf.hyp0
    refine .orE (zero_or_succ b) ?_ ?_
    · have en : (b ≐ zero) :: Δ ⊢[PRAAx] a*a ≐ t :=
        zero_sq_alg ((add_comm _ _).eqTrans he.wk.wk) Prf.hyp0
      exact (val_congr p en.eqSymm).eqTrans ((val_mul hp.wk.wk ha.wk ha.wk).eqTrans
        ((dbl (val p a)).eqSymm.eqTrans (congrMul (.eqRefl two) (coord_skip_right p a b ha.wk Prf.hyp0).eqSymm)))
    · let Θ := (b ≐ succ (pred b)) :: Δ
      have hb : Θ ⊢[PRAAx] b ≐ succ (pred b) := Prf.hyp0
      have h₂ : Θ ⊢[PRAAx] le two p := hp.wk.wk.andE₁
      have ea := cof_eq (m := a) h₂
      have eb := cof_eq (m := b) h₂
      have ua := cof_not_dvd h₂ ha.wk
      have ub := cof_not_dvd h₂ hb
      have e := coord_both p a b ha.wk hb
      refine .orE (le_total (val p a) (val p b)) ?_ ?_
      · have x := val_of_decomp hp.wk.wk.wk ho.wk.wk.wk hi.wk.wk.wk he.wk.wk.wk ht.wk.wk.wk ea.wk
          (shift_decomp eb.wk Prf.hyp0) ua.wk
        exact x.eqTrans (congrMul (.eqRefl two) (e.wk.eqTrans (meet_left Prf.hyp0)).eqSymm)
      · have x := val_of_decomp' hp.wk.wk.wk ho.wk.wk.wk hi.wk.wk.wk he.wk.wk.wk ht.wk.wk.wk
          (shift_decomp ea.wk Prf.hyp0) eb.wk ub.wk
        exact x.eqTrans (congrMul (.eqRefl two) (e.wk.eqTrans (meet_right Prf.hyp0)).eqSymm)

def coefficientValuation (p q : PTm n) : ZT n :=
  ⟨coordinateExponent p (zabs (re (rawGaussian q))) (zabs (im (rawGaussian q))), val p (rawDen q)⟩

theorem squared_norm_valuation (p q : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (ho : Γ ⊢[PRAAx] par p ≐ one)
    (hi : Γ ⊢[PRAAx] par (half p) ≐ one) (hc : Γ ⊢[PRAAx] canonical q)
    (hn : Γ ⊢[PRAAx] neg (q ≐ qzero)) :
    Γ ⊢[PRAAx] nonzero (qnormSq q) ⋏ ZT.eq (value p (qnormSq q)) (ZT.ofNat two * coefficientValuation p q) := by
  let z := rawGaussian q
  let D := rawDen q
  let A := zabs (re z)
  let B := zabs (im z)
  let t := normNumerator q
  have hE : Γ ⊢[PRAAx] le one D := raw_den_positive q
  have ht : Γ ⊢[PRAAx] le one t := GaussianRationalFiniteRoots.norm_positive_of_nonzero q hc hn
  have eq : Γ ⊢[PRAAx] A*A+B*B ≐ t := by
    apply deriveNat
    rw [Q.mk_add,map_add,zabs_sq,zabs_sq]
    simpa only [pow_two,t,z,normNumerator] using (normSq_eval (Γ := Γ) z).symm
  have base := value_of_representation p (qnormSq q) (D*D) (ZT.ofNat t) hp
    (le_congr (.eqRefl _) (zabs_ofNat t).eqSymm ht)
    (RationalAlgebra.positive_product hE hE) (qnormSq_represents q z D hE (raw_represents q))
  have num := (val_congr p (zabs_ofNat t)).eqTrans
    (sum_of_squares_valuation p A B t hp ho hi eq (Common.pos_of_one_le ht))
  have den := val_mul hp (Common.pos_of_one_le hE) (Common.pos_of_one_le hE)
  refine .andI base.andE₁ (ZT.derive ?_)
  rw [ZT.toZ_eq base.andE₂,ZT.toZ_mul,ZT.toZ_ofNat]
  simp only [coefficientValuation,ZT.toZ]
  rw [natEq num,natEq den]
  simp only [A,B,z,D,Q.mk_mul,map_mul,Q.mk_add,map_add]
  have t2 := natEq (succ_eq_add_one (Γ := Γ) one)
  simp only [Q.mk_add,map_add,Q.mk_one,map_one] at t2
  rw [t2]
  ring

theorem squared_norm_valuation_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 2
    (prime (var 0) ⟶ par (var 0) ≐ one ⟶ par (half (var 0)) ≐ one ⟶ canonical (var 1) ⟶
      neg (var 1 ≐ qzero) ⟶ nonzero (qnormSq (var 1)) ⋏
        ZT.eq (value (var 0) (qnormSq (var 1))) (ZT.ofNat two * coefficientValuation (var 0) (var 1))) :=
  closeUniv 2 (.impI (.impI (.impI (.impI (.impI
    (squared_norm_valuation _ _ Prf.hyp1.wk.wk.wk Prf.hyp1.wk.wk Prf.hyp1.wk Prf.hyp1 Prf.hyp0))))))

end LeanProofs.IPRA.Analysis.GaussianRationalInertPrimeNorm
