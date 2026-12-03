import IPRADerivations.Foundations.MixedRadix

/-!
# Bounded sums of powers of one radix

The literal sum with weights `B^i` is the mixed-radix sum with a
constant radix at every position. This gives its exact range and digit
readback from a single bounded digit hypothesis.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.ConstantRadixPacking

open_ipra
open MixedRadix (Cd Pl dP)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private abbrev radixBody : PTm 2 := fstT (var 1)

private def digitBody (d : PTm 2) : PTm 2 :=
  Syn.subst ![var 0, sndT (var 1)] d

/-- One digit times its usual power weight, with parameter `pairT B x`. -/
def weightedDigitBody (d : PTm 2) : PTm 2 :=
  digitBody d * pw (fstT (var 1)) (var 0)

/-- The literal sum of `d(i,x) * B^i` below the width `N`. -/
def packed (d : PTm 2) (N x B : PTm n) : PTm n :=
  ap2 (sumF (weightedDigitBody d)) N (pairT B x)

ipra_subst packed [subst_ap2, subst_pairT]

private theorem radix_body_at (i x B : PTm n) :
    Γ ⊢[PRAAx] inst2 radixBody i (pairT B x) ≐ B := by
  simpa [radixBody, inst2] using
    fst_pair (Γ := Γ) B x

private theorem digit_body_at (d : PTm 2) (i x B : PTm n) :
    Γ ⊢[PRAAx] inst2 (digitBody d) i (pairT B x) ≐ inst2 d i x := by
  have h : inst2 (digitBody d) i (pairT B x) = inst2 d i (sndT (pairT B x)) := by
    simp only [digitBody, inst2, Syn.subst_subst]
    congr 1
    funext j
    fin_cases j <;> simp
  rw [h]
  exact congrInst2 d (.eqRefl i) (snd_pair B x)

/-- Read a term of the literal sum at an arbitrary object index. -/
theorem weighted_digit_body_at (d : PTm 2) (i x B : PTm n) :
    Γ ⊢[PRAAx] inst2 (weightedDigitBody d) i (pairT B x) ≐ inst2 d i x * pw B i := by
  have h : inst2 (weightedDigitBody d) i (pairT B x) =
      inst2 (digitBody d) i (pairT B x) * pw (inst2 radixBody i (pairT B x)) i := by
    simp [weightedDigitBody, radixBody, inst2]
  rw [h]
  exact congrMul (digit_body_at d i x B) (congrAp2 powF (.eqRefl i) (radix_body_at i x B))

private theorem constant_places (N x B : PTm n) :
    Γ ⊢[PRAAx] Pl radixBody N (pairT B x) ≐ pw B N := by
  refine prod_const_of radixBody N B (pairT B x) (.allI (.impI ?_))
  rw [shift_pairT]
  exact radix_body_at (var 0) (Syn.shift x) (Syn.shift B)

private theorem packed_eq_mixed (d : PTm 2) (N x B : PTm n) :
    Γ ⊢[PRAAx] packed d N x B ≐ Cd radixBody (digitBody d) N (pairT B x) := by
  refine sum_congr_bounded _ _ _ _ N (.allI (.impI ?_))
  rw [shift_pairT, MixedRadix.inst2_dP]
  exact (weighted_digit_body_at d (var 0) (Syn.shift x) (Syn.shift B)).eqTrans
    (congrMul (digit_body_at d (var 0) (Syn.shift x) (Syn.shift B)).eqSymm
      (constant_places (var 0) (Syn.shift x) (Syn.shift B)).eqSymm)

private theorem mixed_digits_bounded (d : PTm 2) (N x B : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      lt (inst2 d (var 0) (Syn.shift x)) (Syn.shift B))) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      lt (inst2 (digitBody d) (var 0) (Syn.shift (pairT B x)))
        (inst2 radixBody (var 0) (Syn.shift (pairT B x)))) := by
  refine .allI (.impI ?_)
  rw [shift_pairT]
  exact lt_congr (digit_body_at d _ _ _).eqSymm (radix_body_at _ _ _).eqSymm
    (.impE h.allOpen.wk Prf.hyp0)

/-- Every bounded digit body has a literal packed sum below `B^N`. -/
theorem packed_lt (d : PTm 2) (N x B : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      lt (inst2 d (var 0) (Syn.shift x)) (Syn.shift B))) :
    Γ ⊢[PRAAx] lt (packed d N x B) (pw B N) :=
  lt_congr (packed_eq_mixed d N x B).eqSymm (constant_places N x B)
    (MixedRadix.code_lt _ _ _ _ (mixed_digits_bounded d N x B h))

/-- Quotient and remainder recover every live digit of the same
literal packed sum. -/
theorem packed_digit (d : PTm 2) (N x B i : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      lt (inst2 d (var 0) (Syn.shift x)) (Syn.shift B)))
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] rem (quo (packed d N x B) (pw B i)) B ≐ inst2 d i x := by
  let t := monus N (succ i)
  have he : Γ ⊢[PRAAx] succ i + t ≐ N := (eq_add_of_le hi).eqSymm
  have hc : Γ ⊢[PRAAx] Cd radixBody (digitBody d) (succ i + t) (pairT B x) ≐ packed d N x B :=
    (congrAp2 (sumF (dP radixBody (digitBody d))) he (.eqRefl _)).eqTrans
      (packed_eq_mixed d N x B).eqSymm
  have hdigits := mixed_digits_bounded d N x B h
  have hspan : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (succ i + t)) ⟶
      lt (inst2 (digitBody d) (var 0) (Syn.shift (pairT B x)))
        (inst2 radixBody (var 0) (Syn.shift (pairT B x)))) := by
    refine .allI (.impI ?_)
    exact .impE hdigits.allOpen.wk (lt_congr (.eqRefl _) (Order.shift_eq he).wk Prf.hyp0)
  have hread := MixedRadix.decode (r := radixBody) (d := digitBody d)
    (x := pairT B x) (i := i) (t := t) hspan
  exact (congrAp2 remF (congrAp2 quoF hc (constant_places i x B)) (radix_body_at i x B)).eqSymm.eqTrans
    (hread.eqTrans (digit_body_at d i x B))

end LeanProofs.IPRA.Foundations.ConstantRadixPacking
