import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.ChangedLevelPrimeFactor
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.SlackRemoval.RationalClosure

/-! Four explicit arithmetic costs for the original refined right-edge comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 630000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightCofinalCosts

open_ipra
open LeanProofs.IPRA.Analysis
open ChangedLevelPrimeFactor (sampleCost)
open GaussianCoefficientNameBounds (unit)
open GaussianExponentialReference (unit_monotone)
open RationalClosure (succ_le_two_pow)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The two observation errors use one raw and Taylor sample precision. -/
def observationCost (D Ct Cr : PTm n) : PTm n := two*D*(Ct+Cr)

/-- The two difference-quotient errors use the same refined mesh. -/
def meshCost (B M : PTm n) : PTm n := M+num 32*(B*B)

/-- The phase and coefficient comparisons use the same dyadic clock. -/
def clockCost (D X B : PTm n) : PTm n :=
  (num 32*D+num 4*(B+num 6))+X*(succ X*(B*sampleCost)+num 9)

private theorem unit_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] unit a ≐ unit b :=
  congrAp2 powF h (.eqRefl two)

/-- Multiply two bounds and combine their dyadic exponents. -/
theorem mul_unit_bound {x y a b c : PTm n}
    (hx : Γ ⊢[PRAAx] le x (unit a)) (hy : Γ ⊢[PRAAx] le y (unit b))
    (e : Γ ⊢[PRAAx] a+b ≐ c) : Γ ⊢[PRAAx] le (x*y) (unit c) :=
  le_congr (.eqRefl _) ((pw_add two a b).eqSymm.eqTrans (unit_congr e)) (Common.mul_le_mul hx hy)

private theorem add_unit_bound {x y a : PTm n}
    (hx : Γ ⊢[PRAAx] le x (unit a)) (hy : Γ ⊢[PRAAx] le y (unit a)) :
    Γ ⊢[PRAAx] le (x+y) (unit (succ a)) := by
  have sum : Γ ⊢[PRAAx] unit a+unit a ≐ unit a*two := by ipra_ring
  exact le_congr (.eqRefl _) (sum.eqTrans (pw_succ two a).eqSymm) (Common.add_le_add hx hy)

private theorem lower_constant (a b : ℕ) (L : PTm n)
    (hab : Γ ⊢[PRAAx] le (num a) (num (2^b))) (hb : Γ ⊢[PRAAx] le (num b) L) :
    Γ ⊢[PRAAx] le (num a) (unit L) :=
  le_trans (le_congr (.eqRefl _) (pw_numeral 2 b).eqSymm hab) (unit_monotone hb)

/-- On a dyadic refinement, the exact observation, mesh, clock and
hyperbola terms each fit one quarter of the requested dyadic tolerance. -/
theorem elementary_costs_paid (s L D X B Ct Cr M : PTm n)
    (hs : Γ ⊢[PRAAx] le (s+num 32) L)
    (hDlo : Γ ⊢[PRAAx] le (unit (num 4*L)) D)
    (hDhi : Γ ⊢[PRAAx] le D (unit (num 5*L)))
    (hX : Γ ⊢[PRAAx] le X (unit (num 257*L)))
    (hB : Γ ⊢[PRAAx] le B (num 257*L))
    (hObs : Γ ⊢[PRAAx] le (Ct+Cr) (unit L))
    (hM : Γ ⊢[PRAAx] le M (unit L))
    (hSample : Γ ⊢[PRAAx] le sampleCost (unit L)) :
    Γ ⊢[PRAAx] le (observationCost D Ct Cr*unit (s+two)) (unit (num 8*L)) ⋏
      le (meshCost B M*unit (s+two)) D ⋏
      le (clockCost D X B*unit (s+two)) (unit (num 1024*L)) ⋏
      le (num 867*B*unit (s+two)) (num 256*unit (num 128*L)) := by
  have h32 : Γ ⊢[PRAAx] le (num 32) L := le_trans (le_add_left _ _) hs
  have hL := le_trans (le_succ_self L) (succ_le_two_pow (Γ := Γ) L)
  have hTarget : Γ ⊢[PRAAx] le (unit (s+two)) (unit L) :=
    unit_monotone (le_trans (add_le_add_left s (le_of_eq_add (d := num 30) (by ipra_ring))) hs)
  have hTwo : Γ ⊢[PRAAx] le two (unit L) :=
    lower_constant 2 1 L (le_refl _) (le_trans (Common.one_le_succ (num 31)) h32)
  have h4 : Γ ⊢[PRAAx] le (num 4) (unit L) :=
    lower_constant 4 2 L (le_refl _) (le_trans
      (le_of_eq_add (d := num 30) (by ipra_ring)) h32)
  have h9 : Γ ⊢[PRAAx] le (num 9) (unit L) :=
    lower_constant 9 4 L (le_of_eq_add (d := num 7) (by ipra_ring))
      (le_trans (le_of_eq_add (d := num 28) (by ipra_ring)) h32)
  have h32Unit : Γ ⊢[PRAAx] le (num 32) (unit L) :=
    lower_constant 32 5 L (le_refl _) (le_trans
      (le_of_eq_add (d := num 27) (by ipra_ring)) h32)
  have h867 : Γ ⊢[PRAAx] le (num 867) (unit L) :=
    lower_constant 867 10 L (le_of_eq_add (d := num 157) (by ipra_ring))
      (le_trans (le_of_eq_add (d := num 22) (by ipra_ring)) h32)
  have obsCore : Γ ⊢[PRAAx] le (D*(Ct+Cr)) (unit (num 6*L)) :=
    mul_unit_bound hDhi hObs (by ipra_ring)
  have obs : Γ ⊢[PRAAx] le (observationCost D Ct Cr*unit (s+two)) (unit (num 8*L)) := by
    have first := mul_unit_bound hTwo obsCore (show Γ ⊢[PRAAx] L+num 6*L ≐ num 7*L by ipra_ring)
    have next := mul_unit_bound first hTarget (show Γ ⊢[PRAAx] num 7*L+L ≐ num 8*L by ipra_ring)
    exact le_congr (by dsimp only [observationCost]; ipra_ring) (.eqRefl _) next
  have hB512 : Γ ⊢[PRAAx] le B (num 512*unit L) :=
    le_trans hB (Common.mul_le_mul (le_of_eq_add (d := num 255) (by ipra_ring)) hL)
  have hB9 : Γ ⊢[PRAAx] le B (unit (L+num 9)) := by
    have eq : Γ ⊢[PRAAx] unit (L+num 9) ≐ unit L*num 512 := pw_add_numeral 2 9 L
    exact le_congr (.eqRefl _) ((mul_comm _ _).eqTrans eq.eqSymm) hB512
  have hB2 : Γ ⊢[PRAAx] le B (unit (num 2*L)) :=
    le_trans hB9 (unit_monotone (le_congr (.eqRefl _) (by ipra_ring)
      (add_le_add_left L (le_trans (le_of_eq_add (d := num 23) (by ipra_ring)) h32))))
  have Bsquare : Γ ⊢[PRAAx] le (B*B) (unit (num 2*L+num 18)) :=
    mul_unit_bound hB9 hB9 (by ipra_ring)
  have stepSquare : Γ ⊢[PRAAx] le (num 32*(B*B)) (unit (num 2*L+num 23)) :=
    mul_unit_bound (le_congr (.eqRefl _) (pw_numeral 2 5).eqSymm (le_refl _)) Bsquare (by ipra_ring)
  have bigMesh : Γ ⊢[PRAAx] le (meshCost B M) (unit (num 3*L)) := by
    have hM' : Γ ⊢[PRAAx] le M (unit (num 2*L+num 23)) :=
      le_trans hM (unit_monotone (le_of_eq_add (d := L+num 23) (by ipra_ring)))
    have mid : Γ ⊢[PRAAx] le (meshCost B M) (unit (num 2*L+num 24)) :=
      le_congr (.eqRefl _) (unit_congr (by ipra_ring)) (add_unit_bound hM' stepSquare)
    exact le_trans mid (unit_monotone (le_congr (.eqRefl _) (by ipra_ring)
      (add_le_add_left (num 2*L) (le_trans (le_of_eq_add (d := num 8) (by ipra_ring)) h32))))
  have mesh := le_trans (mul_unit_bound bigMesh hTarget
    (show Γ ⊢[PRAAx] num 3*L+L ≐ num 4*L by ipra_ring)) hDlo
  have rectCore : Γ ⊢[PRAAx] le (num 867*B) (unit (num 3*L)) :=
    mul_unit_bound h867 hB2 (by ipra_ring)
  have rectUnit : Γ ⊢[PRAAx] le (unit (num 4*L)) (unit (num 128*L)) :=
    unit_monotone (le_of_eq_add (d := num 124*L) (by ipra_ring))
  have rect : Γ ⊢[PRAAx] le (num 867*B*unit (s+two)) (num 256*unit (num 128*L)) :=
    le_trans (mul_unit_bound rectCore hTarget (by ipra_ring))
      (le_trans rectUnit (le_of_eq_add (d := num 255*unit (num 128*L)) (by ipra_ring)))
  have succX : Γ ⊢[PRAAx] le (succ X) (unit (num 258*L)) := by
    have more : Γ ⊢[PRAAx] le (X+one) (unit (succ (num 257*L))) :=
      add_unit_bound hX (GaussianCoefficientNameBounds.unit_positive _)
    exact le_congr (by ipra_ring) (.eqRefl _)
      (le_trans more (unit_monotone (le_congr (by ipra_ring) (by ipra_ring)
        (add_le_add_left (num 257*L) (le_trans (Common.one_le_succ (num 31)) h32)))))
  have inputLog : Γ ⊢[PRAAx] le (B*sampleCost) (unit (num 3*L)) :=
    mul_unit_bound hB2 hSample (by ipra_ring)
  have row : Γ ⊢[PRAAx] le (succ X*(B*sampleCost)) (unit (num 261*L)) :=
    mul_unit_bound succX inputLog (by ipra_ring)
  have h9' : Γ ⊢[PRAAx] le (num 9) (unit (num 261*L)) :=
    le_trans h9 (unit_monotone (le_of_eq_add (d := num 260*L) (by ipra_ring)))
  have payRow : Γ ⊢[PRAAx] le (succ X*(B*sampleCost)+num 9) (unit (num 262*L)) :=
    le_trans (add_unit_bound row h9') (unit_monotone (le_congr (by ipra_ring) (by ipra_ring)
      (add_le_add_left (num 261*L) (le_trans (Common.one_le_succ (num 31)) h32))))
  have convolution : Γ ⊢[PRAAx] le (X*(succ X*(B*sampleCost)+num 9)) (unit (num 519*L)) :=
    mul_unit_bound hX payRow (by ipra_ring)
  have phaseA : Γ ⊢[PRAAx] le (num 32*D) (unit (num 6*L)) :=
    mul_unit_bound h32Unit hDhi (by ipra_ring)
  have small6 : Γ ⊢[PRAAx] le (num 6) (unit (num 2*L)) :=
    le_trans (le_of_eq_add (d := num 3) (by ipra_ring))
      (le_trans h9 (unit_monotone (le_of_eq_add (d := L) (by ipra_ring))))
  have log : Γ ⊢[PRAAx] le (B+num 6) (unit (num 3*L)) :=
    le_trans (add_unit_bound hB2 small6) (unit_monotone (le_congr (by ipra_ring) (by ipra_ring)
      (add_le_add_left (num 2*L) (le_trans (Common.one_le_succ (num 31)) h32))))
  have phaseB : Γ ⊢[PRAAx] le (num 4*(B+num 6)) (unit (num 4*L)) :=
    mul_unit_bound h4 log (by ipra_ring)
  have phaseLarge : Γ ⊢[PRAAx] le (num 32*D+num 4*(B+num 6)) (unit (num 519*L)) := by
    have smaller := le_trans phaseB (unit_monotone
      (le_of_eq_add (d := num 2*L) (by ipra_ring)) : Γ ⊢[PRAAx] le (unit (num 4*L)) (unit (num 6*L)))
    have phase : Γ ⊢[PRAAx] le (num 32*D+num 4*(B+num 6)) (unit (num 7*L)) :=
      le_trans (add_unit_bound phaseA smaller) (unit_monotone
        (le_congr (by ipra_ring) (by ipra_ring)
          (add_le_add_left (num 6*L) (le_trans (Common.one_le_succ (num 31)) h32))))
    exact le_trans phase (unit_monotone (le_of_eq_add (d := num 512*L) (by ipra_ring)))
  have clockBound : Γ ⊢[PRAAx] le (clockCost D X B) (unit (num 520*L)) :=
    le_trans (add_unit_bound phaseLarge convolution) (unit_monotone
      (le_congr (by ipra_ring) (by ipra_ring)
        (add_le_add_left (num 519*L) (le_trans (Common.one_le_succ (num 31)) h32))))
  have clock : Γ ⊢[PRAAx] le (clockCost D X B*unit (s+two)) (unit (num 1024*L)) :=
    le_trans (mul_unit_bound clockBound hTarget
    (show Γ ⊢[PRAAx] num 520*L+L ≐ num 521*L by ipra_ring))
    (unit_monotone (le_of_eq_add (d := num 503*L) (by ipra_ring)))
  exact .andI obs (.andI mesh (.andI clock rect))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightCofinalCosts
