import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorDegreeBudget

/-!
# Upper bound on the scheduled Taylor term count

At stage `2^u`, the original term count is at most `2^(21*u)`.
The bound uses only the literal anchor, coefficient magnitude, stride,
and the checked upper bound for the original binary-length search.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLocalTermCountBound

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRootSchedule (binary_length_correct)
open QuarticTaylorBudgets (strictBinaryLength termCountFor)
open QuarticTaylorCoefficientProgram (anchor)
open RetainedTaylorDegreeBudget (blockSize magnitude)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem unit_mono {a b : PTm n} (h : Γ ⊢[PRAAx] le a b) : Γ ⊢[PRAAx] le (unit a) (unit b) :=
  pw_le_pw_exp Common.one_le_two h

private theorem unit_self (u : PTm n) : Γ ⊢[PRAAx] le u (unit u) :=
  le_trans (le_succ_self u) (RationalClosure.succ_le_two_pow u)

private theorem product_bound {x y a b : PTm n} (hx : Γ ⊢[PRAAx] le x (unit a))
    (hy : Γ ⊢[PRAAx] le y (unit b)) : Γ ⊢[PRAAx] le (x*y) (unit (a+b)) :=
  le_congr (.eqRefl _) (pw_add two a b).eqSymm (Common.mul_le_mul hx hy)

private theorem square_bound {x a : PTm n} (hx : Γ ⊢[PRAAx] le x (unit a)) :
    Γ ⊢[PRAAx] le (pw x two) (unit (a*two)) :=
  le_congr (.eqRefl _) (pw_pow two a two) (pw_le_pw two hx)

private theorem double_bound (a u : PTm n) (hu : Γ ⊢[PRAAx] le one u) :
    Γ ⊢[PRAAx] le (unit a+unit a) (unit (a+u)) := by
  have eq : Γ ⊢[PRAAx] unit (a+one) ≐ unit a+unit a :=
    (pw_add two a one).eqTrans ((congrMul (.eqRefl _) (pw_one two)).eqTrans (by unfold unit; ipra_ring))
  exact le_congr eq (.eqRefl _) (unit_mono (add_le_add_left a hu))

private theorem anchor_upper (J u : PTm n) (hbig : Γ ⊢[PRAAx] le (num 1024) u)
    (hJ : Γ ⊢[PRAAx] le (J+num 12) u) :
    Γ ⊢[PRAAx] le (anchor J) (unit (num 3*u)) := by
  have hc : Γ ⊢[PRAAx] le (num 10) u :=
    le_trans (le_of_eq_add (d := num 1014) (by ipra_ring)) hbig
  have base := product_bound (unit_mono hc) (square_bound (le_trans hJ (unit_self u)))
  exact le_congr (.eqRefl _) (congrAp2 powF (by ipra_ring) (.eqRefl _)) base

private theorem stride_upper (J u : PTm n) (hbig : Γ ⊢[PRAAx] le (num 1024) u)
    (hJ : Γ ⊢[PRAAx] le (J+num 12) u) :
    Γ ⊢[PRAAx] le (blockSize J) (unit (num 4*u)) := by
  have hc : Γ ⊢[PRAAx] le (num 7) u :=
    le_trans (le_of_eq_add (d := num 1017) (by ipra_ring)) hbig
  exact le_congr (.eqRefl _) (congrAp2 powF (by ipra_ring) (.eqRefl _))
    (product_bound (unit_mono hc) (anchor_upper J u hbig hJ))

/-- The literal report coefficient magnitude is at most `2^(8*u)`
under the same scale guards as the term count. -/
theorem magnitude_upper (q J u : PTm n) (hbig : Γ ⊢[PRAAx] le (num 1024) u)
    (hq : Γ ⊢[PRAAx] le (succ q) u) (hJ : Γ ⊢[PRAAx] le (J+num 12) u) :
    Γ ⊢[PRAAx] le (magnitude q J) (unit (num 8*u)) := by
  have hc : Γ ⊢[PRAAx] le (num 11) u :=
    le_trans (le_of_eq_add (d := num 1013) (by ipra_ring)) hbig
  let a := num 10+u*two
  have ha : Γ ⊢[PRAAx] le (anchor J) (unit a) :=
    product_bound (le_refl (unit (num 10))) (square_bound (le_trans hJ (unit_self u)))
  have hs : Γ ⊢[PRAAx] le (succ (anchor J)) (unit (a+one)) :=
    le_trans (le_congr (succ_eq_add_one _).eqSymm (.eqRefl _)
      (add_le_add₂ ha (unit_positive a))) (double_bound a one (le_refl one))
  have ha3 : Γ ⊢[PRAAx] le (succ (anchor J)) (unit (num 3*u)) :=
    le_trans hs (unit_mono (le_congr (by dsimp only [a]; ipra_ring) (by ipra_ring)
      (add_le_add_right (u*two) hc)))
  have linear := product_bound (unit_mono hc) (le_trans hq (unit_self u))
  have all := product_bound linear (square_bound ha3)
  exact le_congr (.eqRefl _) (congrAp2 powF (by ipra_ring) (.eqRefl _)) all

private theorem strict_length_upper (q J u : PTm n) (hbig : Γ ⊢[PRAAx] le (num 1024) u)
    (hq : Γ ⊢[PRAAx] le (succ q) u) (hJ : Γ ⊢[PRAAx] le (J+num 12) u) :
    Γ ⊢[PRAAx] le (strictBinaryLength (two*magnitude q J*blockSize J)) (unit (num 16*u)) := by
  let X := two*magnitude q J*blockSize J
  have hu := le_trans (Common.one_le_succ q) hq
  have ht : Γ ⊢[PRAAx] le two u :=
    le_trans (le_of_eq_add (d := num 1022) (by ipra_ring)) hbig
  have a : Γ ⊢[PRAAx] le X (unit (num 15*u)) := by
    have pay : Γ ⊢[PRAAx] le (num 8*u) (num 10*u) := le_of_eq_add (d := two*u) (by ipra_ring)
    have mag := le_trans (magnitude_upper q J u hbig hq hJ) (unit_mono pay)
    have b := product_bound (product_bound (le_trans ht (unit_self u)) mag) (stride_upper J u hbig hJ)
    exact le_congr (.eqRefl _) (congrAp2 powF (by ipra_ring) (.eqRefl _)) b
  have hU : Γ ⊢[PRAAx] le u (num 15*u) :=
    le_of_eq_add (d := num 14*u) (by ipra_ring)
  have c := le_trans (le_trans ht (unit_self u)) (unit_mono hU)
  have d := le_trans (Common.monus_le_self X (succ zero)) a
  have total := le_trans (add_le_add₂ c d) (double_bound (num 15*u) u hu)
  exact le_trans (binary_length_correct (two+monus X (succ zero))).andE₂
    (le_congr (.eqRefl _) (congrAp2 powF (by ipra_ring) (.eqRefl _)) total)

theorem term_count_upper (q J u : PTm n)
    (hbig : Γ ⊢[PRAAx] le (num 1024) u) (hq : Γ ⊢[PRAAx] le (succ q) u) (hJ : Γ ⊢[PRAAx] le (J+num 12) u) :
    Γ ⊢[PRAAx] le (termCountFor q J (unit u)) (unit (num 21*u)) := by
  have hu := le_trans (Common.one_le_succ q) hq
  have hU : Γ ⊢[PRAAx] le u (num 16*u) :=
    le_of_eq_add (d := num 15*u) (by ipra_ring)
  have hs := add_le_add₂ (unit_mono hU) (strict_length_upper q J u hbig hq hJ)
  have sum : Γ ⊢[PRAAx] le (unit u+strictBinaryLength (two*magnitude q J*blockSize J)) (unit (num 17*u)) :=
    le_trans hs (le_congr (.eqRefl _) (congrAp2 powF (by ipra_ring) (.eqRefl _)) (double_bound (num 16*u) u hu))
  exact le_congr (.eqRefl _) (congrAp2 powF (by ipra_ring) (.eqRefl _))
    (product_bound (stride_upper J u hbig hJ) sum)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLocalTermCountBound
