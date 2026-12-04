import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.ComplexQuarticCauchyReading
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.ComplexQuarticNameMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Gaussian.StandardGaussianDistance

/-!
# Standard-model reading of the scheduled quartic rectangle margin

The finite center, rectangle widths, and tail test are the original
object-language guards. Their exact model interpretation supplies the
lower norm comparison for every sufficiently late compiled observation.
The established L-function limit then retains the same lower margin.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComplexQuarticNameMarginReading

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms)
open StandardArithmetic (holds_le eval_succ eval_zero)
open StandardGaussian (readGaussian readGaussian_subst)
open StandardGaussianDistance (lower_sound)
open ComplexQuarticCauchyName (data nameF)
open ComplexQuarticNameMargin (guards later_rectangle_margin)
open ComplexQuarticCauchyReading (Valid eval_source standardSample standardSample_tendsto_LFunction)
open ComplexQuarticTableReading (argument)
open QuarticCharacterReading (character)
open Filter

variable {k : Nat}

private theorem eval_num (n : Nat) (e : Fin k → Nat) : termValue (num n) e = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [num, eval_succ, ih]

/-- Standard reading of the literal query at arbitrary arithmetic arguments. -/
theorem read_name_query (s m a b tpos tneg den R : PTm k) (e : Fin k → Nat) :
    readGaussian (ap2 nameF s (data m a b tpos tneg den R)) e =
      standardSample (termValue s e) (termValue m e) (termValue a e) (termValue b e)
        (termValue tpos e) (termValue tneg e) (termValue den e) (termValue R e) := by
  let f : PTm 8 := ap2 nameF (var 0) (data (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7))
  let σ : Fin 8 → PTm k := ![s,m,a,b,tpos,tneg,den,R]
  have sf : Syn.subst σ f = ap2 nameF s (data m a b tpos tneg den R) := by
    simp only [f, subst_ap2, ComplexQuarticCauchyName.subst_data, Syn.subst_var, σ]
    rfl
  unfold standardSample
  change readGaussian (ap2 nameF s (data m a b tpos tneg den R)) e = readGaussian f _
  rw [← sf, readGaussian_subst]
  congr 1
  funext j
  fin_cases j <;> rfl

/-- The original margin guards imply the standard source conditions at the target point. -/
theorem guard_valid (t m a b r U tpos tneg spos sneg den R A D : PTm k) (e : Fin k → Nat)
    (h : naturalTerms.Holds (guards t m a b r U tpos tneg spos sneg den R A D) e) :
    Valid (termValue m e) (termValue (a+r) e) (termValue b e) (termValue spos e)
      (termValue sneg e) (termValue den e) (termValue R e) :=
  (eval_source m (a+r) b spos sneg den R e).1 h.1

/-- A certified finite center and a paid rectangle and tail budget imply the same
positive lower margin for the continued Dirichlet L-function at the coded point. -/
theorem LFunction_lower_of_guards (t m a b r U tpos tneg spos sneg den R A D : PTm k) (e : Fin k → Nat)
    (h : naturalTerms.Holds (guards t m a b r U tpos tneg spos sneg den R A D) e) :
    let valid := guard_valid t m a b r U tpos tneg spos sneg den R A D e h
    (1 : ℝ)/(termValue D e : ℝ) ≤ ‖(character (termValue m e) valid.1).LFunction
      (argument (termValue (a+r) e) (termValue b e) (termValue spos e) (termValue sneg e) (termValue den e))‖ := by
  dsimp only
  let v := guard_valid t m a b r U tpos tneg spos sneg den R A D e h
  apply ge_of_tendsto ((standardSample_tendsto_LFunction _ _ _ _ _ _ _ v).norm)
  filter_upwards [eventually_ge_atTop (termValue t e)] with n hn
  let g := guards t m a b r U tpos tneg spos sneg den R A D
  let o := le t (num n)
  let Δ : List (Fm PTm k) := [o,g]
  have trusted : ∀ φ ∈ Δ, naturalTerms.Holds φ e := by
    intro φ hm
    simp only [Δ,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl
    · exact (holds_le t (num n) e).2 (by rw [eval_num]; exact hn)
    · exact h
  have checked : Δ ⊢[PRAAx] g := Prf.hyp1
  have sensed := later_rectangle_margin t (num n) m a b r U tpos tneg spos sneg den R A D checked Prf.hyp0
  have norm := lower_sound e trusted checked.andE₂.andE₁ sensed
  rw [read_name_query, eval_num] at norm
  have hone : termValue (one : PTm k) e = 1 := rfl
  simpa only [hone,Nat.cast_one] using norm

/-- The continued L-function has no zero at a coded point covered by these finite guards. -/
theorem LFunction_ne_zero_of_guards (t m a b r U tpos tneg spos sneg den R A D : PTm k) (e : Fin k → Nat)
    (h : naturalTerms.Holds (guards t m a b r U tpos tneg spos sneg den R A D) e) :
    let valid := guard_valid t m a b r U tpos tneg spos sneg den R A D e h
    (character (termValue m e) valid.1).LFunction
      (argument (termValue (a+r) e) (termValue b e) (termValue spos e) (termValue sneg e) (termValue den e)) ≠ 0 := by
  have hd : 0 < termValue D e := (holds_le one D e).1 h.2.1
  exact norm_pos_iff.mp (_root_.lt_of_lt_of_le (div_pos one_pos (Nat.cast_pos.mpr hd))
    (LFunction_lower_of_guards t m a b r U tpos tneg spos sneg den R A D e h))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComplexQuarticNameMarginReading
