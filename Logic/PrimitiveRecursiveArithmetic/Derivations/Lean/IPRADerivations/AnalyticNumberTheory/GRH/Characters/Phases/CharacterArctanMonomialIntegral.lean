import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.ArctanMonomialGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterPiObservation

/-!
# The signed Machin monomial on the reciprocal grid

The left grid on `[0,1/b]` of denominator `b*N` integrates the signed
monomial of degree `2*j` with error at most `1/(N*b^(2*j+1))`.
The limiting monomial value is the literal `CharacterPiObservation.arctanTerm`,
with the same stored signed unit numerator.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterArctanMonomialIntegral

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (le_mul_mono)
open ComplexLogarithmRemainder (scale normSq normSq_scale)
open GaussianRationalHorner (ofGaussian ofGaussian_represents positive_product represents_congr represents_rescale)
open GaussianRationalMetric (bounded_of_cleared distanceBounded qsub qsub_represents)
open GaussianRootAlgebra (equal_of_values re_scale im_scale re_sub im_sub)
open ArctanMonomialGrid (powerSum deficit deficit_eq deficit_bound)
open CharacterPiObservation (arctanNumerator arctanNumerator_normSq arctanTerm arctanTerm_represents)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The signed left Riemann sum of the degree-`2*j` monomial on `[0,1/b]`. -/
def monomialGridTerm (b N j : PTm n) : PTm n :=
  ofGaussian (scale (powerSum (two*j) N) (arctanNumerator j)) (pw (b*N) (succ (two*j)))

theorem monomial_error (b N j : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] distanceBounded (arctanTerm b j) (monomialGridTerm b N j)
      one (N*pw b (succ (two*j))) := by
  let k := two*j
  let s := arctanNumerator j
  let S := powerSum k N
  let B := pw b (succ k)
  let T := pw N (succ k)
  let D := succ k*B*T
  let R := N*B
  let E := pw (b*N) (succ k)
  let a := GaussianRootAlgebra.sub (scale T s) (scale (succ k) (scale S s))
  have hk : Γ ⊢[PRAAx] le one (succ k) := zero_lt_succ k
  have hB := GaussianFactorBudget.power_positive b (succ k) hb
  have hT := GaussianFactorBudget.power_positive N (succ k) hN
  have hE := GaussianFactorBudget.power_positive (b*N) (succ k) (positive_product b N hb hN)
  have hF := positive_product (succ k) B hk hB
  have hD := positive_product (succ k*B) T hF hT
  have hR := positive_product N B hN hB
  have ha := represents_rescale (arctanTerm b j) s (succ k*B) T (arctanTerm_represents b j hF)
  have hgrid := represents_rescale (monomialGridTerm b N j) (scale S s) E (succ k)
    (ofGaussian_represents _ _ hE)
  have he : Γ ⊢[PRAAx] E*succ k ≐ D :=
    (congrMul (pw_mul_bases b N (succ k)) (.eqRefl _)).eqTrans (by unfold D; ipra_ring)
  have hgrid' := represents_congr (.eqRefl _) (GaussianRootAlgebra.equal_refl _) he hgrid
  have hq := qsub_represents (arctanTerm b j) (monomialGridTerm b N j)
    (scale T s) (scale (succ k) (scale S s)) D hD ha hgrid'
  have hdef : Γ ⊢[PRAAx] GaussianRootAlgebra.equal a (scale (deficit k N) s) := by
    have h := natEq (deficit_eq (Γ := Γ) k N)
    ipra_simps
    apply equal_of_values <;> simp only [a, re_sub, im_sub, re_scale, im_scale] <;>
      dsimp only [T, S] <;> ipra_simps <;> rw [h] <;> ring
  have hq' := represents_congr (.eqRefl _) hdef (.eqRefl _) hq
  have hn : Γ ⊢[PRAAx] normSq (scale (deficit k N) s) ≐ deficit k N*deficit k N :=
    (normSq_scale _ _).eqTrans
      ((congrMul (.eqRefl _) (arctanNumerator_normSq j)).eqTrans (by ipra_ring))
  have hrad : Γ ⊢[PRAAx] R*(succ k*pw N k) ≐ D :=
    (by unfold R; ipra_ring :
      Γ ⊢[PRAAx] R*(succ k*pw N k) ≐ (succ k*B)*(pw N k*N)).eqTrans
      (congrMul (.eqRefl _) (pw_succ N k).eqSymm)
  have hlinear : Γ ⊢[PRAAx] le (R*deficit k N) D :=
    le_congr (.eqRefl _) hrad (mul_le_mul_left R (deficit_bound k N))
  apply bounded_of_cleared _ _ D one R hD hR hq'
  exact le_congr ((by ipra_ring : Γ ⊢[PRAAx] (R*deficit k N)*(R*deficit k N) ≐
      (R*R)*(deficit k N*deficit k N)).eqTrans (congrMul (.eqRefl _) hn.eqSymm))
    (by ipra_ring) (le_mul_mono hlinear hlinear)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterArctanMonomialIntegral
