import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.PrimePowerComparatorTail
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.PrimePowerCutoffEndpoint

/-!
# Transfer the comparator estimate to the literal iPRA endpoint

Both products share the prime layer. A common dyadic envelope pays for
their higher prime powers in either direction. The two cutoff errors fit
the original floor-square-root allowance, including the two raw-product
floor units. Each pair of supplied character estimates then gives both
closed numeral instances of the original product inequalities.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.LiteralPrimeProductEndpoint

open_ipra

variable {k : ℕ}
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open RiemannIPRA (termValue term_subst)
open LeanProofs.ConciseIPRA.PTm (succ zero)
open LiteralPrimeProductReading (literalProduct literal_product_sandwich eval_blog eval_isqrt)
open PrimePowerComparatorTail (comparator_sandwich)
open OneSidedCharacterTransfer (comparator HasCharacterBounds)
open OneSidedReportScale (reportL)
open PrimePowerCutoffEndpoint (comparator_raw_bounds dyadicBudget prove_closed_le)
open StandardArithmetic (eval_eq eval_add eval_mul eval_pw eval_zero)
open StandardGaussianFiniteFolds (eval_numeral)

private def tailCost (m y : ℕ) : ℕ :=
  let b := Nat.log 2 y
  (b+1)*m*b*(y.sqrt+1)

/-- Use the common first layer to compare either full product with the other. -/
private theorem compare_at_cutoff (m y : ℕ) (hm : 0 < m) (hy : 2 ≤ y) :
    let A := termValue (literalProduct (num m) (num y) : PTm 0) Fin.elim0
    let C := comparator m y
    A ≤ C*2^tailCost m y ∧ C ≤ A*2^tailCost m y := by
  have a := literal_product_sandwich (num m : PTm 0) (num y) Fin.elim0
    (by simpa only [eval_numeral] using (Nat.succ_le_of_lt hm)) (by simpa only [eval_numeral] using hy)
  simp only [eval_numeral] at a
  have c := comparator_sandwich m y hm
  exact ⟨a.2.trans (Nat.mul_le_mul_right _ c.1), c.2.trans (Nat.mul_le_mul_right _ a.1)⟩

private theorem transfer_ratios {A₁ A₂ C₁ C₂ L H R : ℕ}
    (low : A₁ ≤ C₁*2^L ∧ C₁ ≤ A₁*2^L)
    (high : A₂ ≤ C₂*2^H ∧ C₂ ≤ A₂*2^H)
    (forward : 2*C₂ ≤ C₁^2*2^R) (backward : C₁^2 ≤ C₂*2^R) :
    2*A₂ ≤ A₁^2*2^(R+2*L+H) ∧ A₁^2 ≤ A₂*2^(R+2*L+H) := by
  have exp : (2 : ℕ)^(R+2*L+H) = 2^R*(2^L)^2*2^H := by
    rw [pow_add, pow_add, Nat.mul_comm 2 L, pow_mul]
  constructor
  · calc
      2*A₂ ≤ 2*C₂*2^H := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 2 high.1
      _ ≤ C₁^2*2^R*2^H := Nat.mul_le_mul_right _ forward
      _ ≤ (A₁*2^L)^2*2^R*2^H :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left low.2 _))
      _ = _ := by rw [exp]; ring
  · calc
      A₁^2 ≤ (C₁*2^L)^2 := Nat.pow_le_pow_left low.1 _
      _ = C₁^2*(2^L)^2 := by rw [mul_pow]
      _ ≤ C₂*2^R*(2^L)^2 := Nat.mul_le_mul_right _ backward
      _ ≤ A₂*2^H*2^R*(2^L)^2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ high.2)
      _ = _ := by rw [exp]; ring

private theorem tail_cost_le (m y n : ℕ) (h : y ≤ 2*n) :
    tailCost m y ≤ m*(reportL n)^2*(y.sqrt+1) := by
  have hlog := Nat.log_mono_right (b := 2) h
  have hL : Nat.log 2 y+1 ≤ reportL n := by
    unfold reportL
    omega
  have hb : Nat.log 2 y ≤ reportL n := by omega
  unfold tailCost
  calc
    _ ≤ reportL n*m*reportL n*(y.sqrt+1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_right _ hL) hb)
    _ = _ := by ring

private theorem high_sqrt_le (n : ℕ) : (2*n).sqrt+1 ≤ 2*(n.sqrt+1) := by
  have hn : n < (n.sqrt+1)^2 := Nat.lt_succ_sqrt' n
  have hmul := Nat.mul_lt_mul_of_pos_left hn (by decide : 0 < 2)
  have h : 2*n < (2*(n.sqrt+1))^2 := by
    apply hmul.trans_le
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ (by decide)
  exact Nat.succ_le_of_lt (Nat.sqrt_lt'.2 h)

private theorem budget_le (m n : ℕ) (hm : 0 < m) (hn : 100 ≤ n) :
    dyadicBudget m n+2+2*tailCost m n+tailCost m (2*n) ≤
      n.sqrt*(4000*(m+1)^4*(reportL n)^2) := by
  let s := n.sqrt
  let W := m*(reportL n)^2
  have hs : 10 ≤ s := Nat.le_sqrt.2 (by omega)
  have hW : 1 ≤ W := by
    have hL : 0 < reportL n := by unfold reportL; omega
    exact Nat.mul_pos hm (pow_pos hL _)
  have hlow : tailCost m n ≤ W*(s+1) :=
    tail_cost_le m n n (by omega)
  have hhigh : tailCost m (2*n) ≤ W*(2*(s+1)) :=
    (tail_cost_le m (2*n) n (Nat.le_refl _)).trans (Nat.mul_le_mul_left W (high_sqrt_le n))
  have scale : (45505*(s+1)+2)*W ≤ (64000*s)*W :=
    Nat.mul_le_mul_right _ (by omega)
  have hm4 : 16*m ≤ (m+1)^4 := by
    have hsq : 4*m ≤ (m+1)^2 := by nlinarith [Nat.zero_le ((m-1)^2), Nat.sub_add_cancel hm]
    have h4 : 4 ≤ (m+1)^2 := Nat.pow_le_pow_left (by omega : 2 ≤ m+1) 2
    calc
      _ = (4*m)*4 := by ring
      _ ≤ (m+1)^2*(m+1)^2 := Nat.mul_le_mul hsq h4
      _ = _ := by ring
  calc
    _ ≤ dyadicBudget m n+2+2*(W*(s+1))+W*(2*(s+1)) := by gcongr
    _ ≤ dyadicBudget m n+2*W+2*(W*(s+1))+W*(2*(s+1)) := by
      gcongr
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left 2 hW
    _ = (45505*(s+1)+2)*W := by unfold dyadicBudget; dsimp only [s,W]; ring
    _ ≤ (64000*s)*W := scale
    _ = s*(4000*(16*m)*(reportL n)^2) := by dsimp only [W]; ring
    _ ≤ _ := by dsimp only [s]; gcongr

/-- Both raw bounds for the original root-degree product at the same
cutoffs and integer allowance as the sentence. -/
theorem literal_raw_bounds (m n : ℕ) (hm : 0 < m) (hn : 100 ≤ n)
    (hc : HasCharacterBounds m n 6500 (reportL n : ℝ)) :
    let X := termValue (literalProduct (num m) (num (2*n)) : PTm 0) Fin.elim0
    let Y := termValue (literalProduct (num m) (num n) : PTm 0) Fin.elim0
    let R := n.sqrt*(4000*(m+1)^4*(reportL n)^2)
    2*X ≤ Y^2*2^R ∧ Y^2 ≤ X*2^R := by
  have cmp := comparator_raw_bounds m n hm hn hc
  have h := transfer_ratios (compare_at_cutoff m n hm (by omega))
    (compare_at_cutoff m (2*n) hm (by omega)) cmp.1 cmp.2
  have exp := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (budget_le m n hm hn)
  exact ⟨h.1.trans (Nat.mul_le_mul_left _ exp), h.2.trans (Nat.mul_le_mul_left _ exp)⟩

private theorem eval_allow (m n : PTm k) (e : Fin k → ℕ) :
    termValue (allowTm m n) e =
      4000*(termValue m e+1)^4*(reportL (termValue n e))^2 := by
  rw [StandardArithmetic.eval_eq e (readAllowance m n)]
  simp only [eval_mul, eval_pw, eval_add, eval_zero, eval_numeral, eval_blog, reportL, Nat.zero_add, Nat.succ_eq_add_one]
  ring

/-- Both original raw ratio formulas have closed iPRA derivations after
substituting the fixed report inputs. -/
theorem prove_literal_raw_at_numerals (d t : ℕ)
    (h : HasCharacterBounds (d+1) (t+100) 6500 (reportL (t+100) : ℝ)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx]
      ratioForward.subst ![num t,num d] ⋏ ratioBackward.subst ![num t,num d] := by
  let e : Fin 2 → ℕ := ![t,d]
  let u : Fin 2 → PTm 0 := ![num t,num d]
  have eu : (fun i => termValue (u i) Fin.elim0) = e := by
    funext i
    fin_cases i <;> exact eval_numeral _ _
  have hm : termValue (degreeTm (var 1)) e = d+1 := by
    simp only [degreeTm, eval_add, eval_numeral, StandardArithmetic.eval_var, e, Matrix.cons_val_one,
      Matrix.cons_val_zero]
  have hn : termValue (cutoffTm (var 0)) e = t+100 := by
    simp only [cutoffTm, eval_add, eval_numeral, StandardArithmetic.eval_var, e, Matrix.cons_val_zero]
  have valueProd (y : PTm 2) :
      termValue (prodAt y) e = termValue
        (literalProduct (num (d+1)) (num (termValue y e)) : PTm 0) Fin.elim0 := by
    change termValue (app _ (five (degreeTm (var 1)) zero zero _ y)) e = _
    unfold literalProduct
    rw [termValue,termValue]
    congr 1
    funext i
    rcases casesFive i with hi | hi | hi | hi | hi <;> subst i
    · change termValue (degreeTm (var 1)) e = termValue (num (d+1)) Fin.elim0
      rw [hm, eval_numeral]
    · rfl
    · rfl
    · rfl
    · change termValue y e = termValue (num (termValue y e)) Fin.elim0
      rw [eval_numeral]
  have lo := valueProd (cutoffTm (var 0 : PTm 2))
  have hi := valueProd (num 2 * cutoffTm (var 0 : PTm 2))
  simp only [eval_mul,eval_numeral,hn] at lo hi
  have price : termValue priceAt e = (t+100).sqrt*(4000*(d+1+1)^4*(reportL (t+100))^2) := by
    simp only [priceAt, rootAt, budgetTm, eval_mul, eval_isqrt, eval_allow, hm, hn]
  have b := literal_raw_bounds (d+1) (t+100) (by omega) (by omega) h
  change ([] : List (Fm PTm 0)) ⊢[PRAAx] ratioForward.subst u ⋏ ratioBackward.subst u
  refine .andI ?_ ?_
  · rw [ratioForward,subst_le]
    apply prove_closed_le
    simp only [term_subst,eu,eval_mul,eval_pw,eval_numeral,hi,lo,price]
    simpa only [pow_two] using b.1
  · rw [ratioBackward,subst_le]
    apply prove_closed_le
    simp only [term_subst,eu,eval_mul,eval_pw,eval_numeral,hi,lo,price]
    simpa only [pow_two] using b.2

/-- Instantiate the original two-binder GRH matrix at the same numerals.
The ratio-to-gap transfer is an object-level iPRA deduction. -/
theorem prove_grh_matrix_at_numerals (d t : ℕ)
    (h : HasCharacterBounds (d+1) (t+100) 6500 (reportL (t+100) : ℝ)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx]
      RHHierarchy.atom RiemannIPRA.excess (num d) zero zero (succ zero) (num t) := by
  let A := ratioForward ⋏ ratioBackward
  let M := RHHierarchy.atom RiemannIPRA.excess (var 1 : PTm 2) zero zero (succ zero) (var 0)
  have adapt : ([] : List (Fm PTm 2)) ⊢[PRAAx] A ⟶ M := by
    have pair : [A] ⊢[PRAAx] ratioForward ⋏ ratioBackward := Prf.hyp0
    have hd := AbsDiff.absd_le (forward_of_ratio pair.andE₁) (backward_of_ratio pair.andE₂)
    exact .impI ((readExcess (var 1) (var 0)).eqTrans (excess_zero_of_gap hd (isqrt_le _)))
  have specialized := adapt.subst (![num t,num d] : Fin 2 → PTm 0)
  have result := Prf.impE specialized (prove_literal_raw_at_numerals d t h)
  simpa only [M, RHHierarchy.subst_atom, Syn.subst_var, ConciseIPRA.PTm.subst_zero,
    ConciseIPRA.PTm.subst_succ, List.map_nil, Matrix.cons_val_zero, Matrix.cons_val_one] using result

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.LiteralPrimeProductEndpoint
