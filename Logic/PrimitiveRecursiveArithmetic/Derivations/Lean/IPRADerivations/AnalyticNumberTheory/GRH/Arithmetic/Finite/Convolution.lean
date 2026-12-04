import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Polynomials.PolyDivide
import IPRADerivations.Core.SumReflect
import IPRADerivations.Core.Fubini

/-!
# GRH in iPRA, step 20: the convolution of coefficient words

Products of polynomials modulo `p` are convolutions of their coefficient words,

    conv(p, a, b, j) = Σ_{i ≤ j} coef(p, a, i) · coef(p, b, j − i),

stated here as a library sum (`Core/Definitions.sumF`) whose body reads the four parameters
`p, a, b, j` from one nested pair `⟨⟨p, a⟩, ⟨b, j⟩⟩` (`pack4`). The library's sum algebra
(`Core/SumLemmas`, `Core/SumReflect`, `Core/Fubini`) then applies directly. This module proves:

* `conv_term`: the terms of the sum, read off the packed parameter;
* `conv_comm`: `conv(p, a, b, j) = conv(p, b, a, j)`, by reflecting the sum (`sum_reflect`) and
  `j ∸ (j ∸ i) = i` for `i ≤ j`.

Commutativity is an identity of natural numbers; it holds before reduction modulo `p`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open scoped Fm
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num pred)
open LeanProofs.ConciseIPRA.Syn (var)

variable {k : Nat} {Γ : List (Fm PTm k)}

/-! ## Packing four parameters -/

theorem congrFstT {x y : PTm k} (h : Γ ⊢[PRAAx] x ≐ y) : Γ ⊢[PRAAx] fstT x ≐ fstT y := by
  unfold fstT
  exact congrMonus h (congrMul (congrAp1 isqrtF h) (congrAp1 isqrtF h))

theorem congrSndT {x y : PTm k} (h : Γ ⊢[PRAAx] x ≐ y) : Γ ⊢[PRAAx] sndT x ≐ sndT y := by
  unfold sndT
  exact congrMonus (congrAp1 isqrtF h) (congrFstT h)

/-- `⟨⟨p, a⟩, ⟨b, j⟩⟩`. -/
abbrev pack4 (p a b j : PTm k) : PTm k := pairT (pairT p a) (pairT b j)

theorem pack4_p (p a b j : PTm k) : Γ ⊢[PRAAx] fstT (fstT (pack4 p a b j)) ≐ p :=
  (congrFstT (fst_pair _ _)).eqTrans (fst_pair _ _)

theorem pack4_a (p a b j : PTm k) : Γ ⊢[PRAAx] sndT (fstT (pack4 p a b j)) ≐ a :=
  (congrSndT (fst_pair _ _)).eqTrans (snd_pair _ _)

theorem pack4_b (p a b j : PTm k) : Γ ⊢[PRAAx] fstT (sndT (pack4 p a b j)) ≐ b :=
  (congrFstT (snd_pair _ _)).eqTrans (fst_pair _ _)

theorem pack4_j (p a b j : PTm k) : Γ ⊢[PRAAx] sndT (sndT (pack4 p a b j)) ≐ j :=
  (congrSndT (snd_pair _ _)).eqTrans (snd_pair _ _)

/-! ## The convolution -/

/-- `coef(p, a, i) · coef(p, b, j ∸ i)`, with `⟨⟨p, a⟩, ⟨b, j⟩⟩` in variable `1`. -/
def convB : PTm 2 :=
  coef (fstT (fstT (var 1))) (sndT (fstT (var 1))) (var 0) *
    coef (fstT (fstT (var 1))) (fstT (sndT (var 1))) (monus (sndT (sndT (var 1))) (var 0))

/-- `conv(p, a, b, j) = Σ_{i ≤ j} coef(p, a, i) · coef(p, b, j − i)`. -/
abbrev conv (p a b j : PTm k) : PTm k := ap2 (sumF convB) (succ j) (pack4 p a b j)

theorem inst2_convB (i y : PTm k) :
    inst2 convB i y =
      coef (fstT (fstT y)) (sndT (fstT y)) i * coef (fstT (fstT y)) (fstT (sndT y)) (monus (sndT (sndT y)) i) := by
  simp only [inst2, convB, coef, rem, quo, pw, PTm.subst_mul, PTm.subst_monus, subst_ap2, subst_fstT,
    subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]

/-- The term `i` of the convolution. -/
theorem conv_term (p a b j i : PTm k) :
    Γ ⊢[PRAAx] inst2 convB i (pack4 p a b j) ≐ coef p a i * coef p b (monus j i) := by
  rw [inst2_convB]
  exact congrMul (coef_congr (pack4_p p a b j) (pack4_a p a b j) (.eqRefl i))
    (coef_congr (pack4_p p a b j) (pack4_b p a b j) (congrMonus (pack4_j p a b j) (.eqRefl i)))

/-! ## Commutativity -/

theorem conv_comm (p a b j : PTm k) : Γ ⊢[PRAAx] conv p a b j ≐ conv p b a j := by
  refine (sum_reflect convB (succ j) (pack4 p a b j)).eqTrans ?_
  refine sum_congr_bounded (rflBody convB) convB _ _ (succ j) (.allI ?_)
  simp only [pack4, shift_pairT, shift_succ'']
  refine .impI ?_
  let sh : PTm k → PTm (k + 1) := Syn.shift
  have hi : (lt (var 0) (succ (sh j)) :: Γ.map Fm.shift) ⊢[PRAAx] lt (var 0) (succ (sh j)) := Prf.hyp0
  have hij : (lt (var 0) (succ (sh j)) :: Γ.map Fm.shift) ⊢[PRAAx] le (var 0) (sh j) :=
    Order.le_of_lt_succ hi
  rw [inst2_rflBody]
  -- Read the reflected index `(j + 1) ∸ (i + 1) = j ∸ i` and the packed parameters.
  have hfst : (lt (var 0) (succ (sh j)) :: Γ.map Fm.shift) ⊢[PRAAx]
      monus (fstT (pairT (succ (sh j)) (pack4 (sh p) (sh a) (sh b) (sh j)))) (succ (var 0)) ≐
        monus (sh j) (var 0) :=
    (congrMonus (fst_pair _ _) (.eqRefl _)).eqTrans (succ_monus_succ _ _)
  have hsnd : (lt (var 0) (succ (sh j)) :: Γ.map Fm.shift) ⊢[PRAAx]
      sndT (pairT (succ (sh j)) (pack4 (sh p) (sh a) (sh b) (sh j))) ≐ pack4 (sh p) (sh a) (sh b) (sh j) :=
    snd_pair _ _
  have lhs : (lt (var 0) (succ (sh j)) :: Γ.map Fm.shift) ⊢[PRAAx]
      inst2 convB (monus (fstT (pairT (succ (sh j)) (pack4 (sh p) (sh a) (sh b) (sh j)))) (succ (var 0)))
          (sndT (pairT (succ (sh j)) (pack4 (sh p) (sh a) (sh b) (sh j)))) ≐
        coef (sh p) (sh a) (monus (sh j) (var 0)) * coef (sh p) (sh b) (var 0) := by
    refine (congrInst2 convB hfst hsnd).eqTrans ((conv_term _ _ _ _ _).eqTrans ?_)
    exact congrMul (.eqRefl _) (coef_congr (.eqRefl _) (.eqRefl _) (Common.monus_monus_of_le hij))
  exact lhs.eqTrans ((mul_comm _ _).eqTrans (conv_term _ _ _ _ _).eqSymm)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
