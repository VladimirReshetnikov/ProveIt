import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.TerminalRowSpanPath
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.TerminalRowMinorSupport

/-!
# Counting actual row-span paths

Use the exact cumulative span test as the validity mask of the terminal
extension product. The empty path passes by its computation. The same
mask also indexes the terminal minor support theorem.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowSpanWeight

open_ipra exports
open TerminalRowSpanPath (pathValid subst_pathValid path_zero path_child)
open TerminalRowSpanExtension (rowExtensionBit row_extension_bit_cases)
open TerminalRowChild (child_row_product)
open TerminalRowMultiplicity (digitRows)
open TerminalRowOrdering (rowProduct)
open TerminalRowExtensionBound (selectionData selectionMask prefixWeight prefix_weight_at)
open TerminalRowWeights (extensions)
open TerminalRowMinor (nonvanishingChoices)
open TerminalRowMinorSupport (minorSupportWeightB extension_product_le_minor_support_of_nonvanishing)
open LeanProofs.IPRA.Foundations.RuntimePermutationFactorialBound (factorial)
open LeanProofs.IPRA.Foundations.BoundedReflection (one_ne_zero)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The validity protocol carries the radix, column count, presented table, and weight data. -/
def validityData (A b N x : PTm n) : PTm n := pairT b (pairT N (pairT A x))

/-- The actual cumulative span test in the three-argument weight interface. -/
def validityB : PTm 3 :=
  pathValid (fstT (sndT (sndT (var 2)))) (fstT (var 2)) (fstT (sndT (var 2))) (var 0) (var 1)

/-- The mask used by the counting theorem is the computed span-path test. -/
theorem validity_at (A b N x R v : PTm n) :
    Γ ⊢[PRAAx] inst3 validityB R v (validityData A b N x) ≐ pathValid A b N R v := by
  show Γ ⊢[PRAAx] Syn.subst ![R, v, validityData A b N x] validityB ≐ _
  simp only [validityB, subst_pathValid, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  let d := validityData A b N x
  have radix : Γ ⊢[PRAAx] fstT d ≐ b := fst_pair _ _
  have inner : Γ ⊢[PRAAx] sndT d ≐ pairT N (pairT A x) := snd_pair _ _
  have columns := (congrFst inner).eqTrans (fst_pair N (pairT A x))
  have table := (congrFst ((congrSnd inner).eqTrans (snd_pair N (pairT A x)))).eqTrans (fst_pair A x)
  change Γ ⊢[PRAAx] pathValid (fstT (sndT (sndT d))) (fstT d) (fstT (sndT d)) R v ≐ _
  ipra_congr (pathValid (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [table, radix, columns, .eqRefl R, .eqRefl v] using [subst_pathValid]

/-- The actual validity mask accepts the initial word. -/
theorem validity_empty (A b N x : PTm n) :
    Γ ⊢[PRAAx] inst3 validityB zero zero (validityData A b N x) ≐ one :=
  (validity_at A b N x zero zero).eqTrans (path_zero A b N zero)

/-- Read an actual prefix weight as the natural row product masked by its span tests. -/
theorem path_prefix_weight_at (w : PTm 2) (A b N x R v : PTm n) :
    Γ ⊢[PRAAx] inst3 (prefixWeight validityB w) R v (pairT b (validityData A b N x)) ≐
      rowProduct w (digitRows b R v) R (validityData A b N x) * LeanProofs.IPRA.Signum.sg (pathValid A b N R v) :=
  (prefix_weight_at validityB w b R (validityData A b N x) v).eqTrans
    (congrMul (.eqRefl _) (Common.congrSg (validity_at A b N x R v)))

/-- The child weight equals the parent weight times the new row weight and its exact extension bit. -/
theorem path_prefix_weight_child (w : PTm 2) (A N x R v : PTm n) {b r : PTm n}
    (hb : Γ ⊢[PRAAx] le one b) (hr : Γ ⊢[PRAAx] lt r b) :
    Γ ⊢[PRAAx] inst3 (prefixWeight validityB w) (succ R) (v*b+r) (pairT b (validityData A b N x)) ≐
      (inst2 w r (validityData A b N x) * rowExtensionBit A (digitRows b R v) R N r) *
        inst3 (prefixWeight validityB w) R v (pairT b (validityData A b N x)) := by
  let d := validityData A b N x
  let e := rowExtensionBit A (digitRows b R v) R N r
  let p := pathValid A b N R v
  have bit : Γ ⊢[PRAAx] LeanProofs.IPRA.Signum.sg (e*p) ≐ e * LeanProofs.IPRA.Signum.sg p := by
    refine .orE (row_extension_bit_cases A (digitRows b R v) R N r) ?_ ?_
    · exact ((Common.congrSg (mul_eq_zero_of_left Prf.hyp0)).eqTrans LeanProofs.IPRA.Signum.sg_zero).eqTrans
        (mul_eq_zero_of_left Prf.hyp0).eqSymm
    · have pass : (e ≐ one) :: Γ ⊢[PRAAx] e ≐ one := Prf.hyp0
      exact (Common.congrSg ((congrMul pass (.eqRefl _)).eqTrans (one_mul _))).eqTrans
        ((congrMul pass (.eqRefl _)).eqTrans (one_mul _)).eqSymm
  refine (path_prefix_weight_at w A b N x (succ R) (v*b+r)).eqTrans ?_
  refine (congrMul (child_row_product w R v d hb hr)
    ((Common.congrSg (path_child A N R v hb hr)).eqTrans bit)).eqTrans ?_
  refine Prf.eqTrans ?_ (congrMul (.eqRefl (inst2 w r d * e)) (path_prefix_weight_at w A b N x R v).eqSymm)
  ipra_ring

/-- Apply the terminal support inequality to the actual span-path mask. The remaining
premises are the successive extension bounds and nonvanishing for the accepted square cuts. -/
theorem path_extension_product_le_minor_support (w bounds : PTm 2) (A b N x : PTm n)
    (hb : Γ ⊢[PRAAx] le one b)
    (hs : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      extensions (prefixWeight validityB w) bounds (var 0) (Syn.shift b)
        (Syn.shift (pairT b (validityData A b N x)))))
    (hn : Γ ⊢[PRAAx] nonvanishingChoices (selectionMask validityB) A
      (selectionData b N (validityData A b N x))) :
    Γ ⊢[PRAAx] le (ap2 (prodF bounds) N (pairT b (pairT b (validityData A b N x))))
      (factorial N * ap2 (sumF (minorSupportWeightB w)) (pw b N)
        (pairT A (selectionData b N (validityData A b N x)))) := by
  have initial := validity_empty (Γ := Γ) A b N x
  exact extension_product_le_minor_support_of_nonvanishing validityB w bounds A b N
    (validityData A b N x) hb (.impI (one_ne_zero _ (initial.wk.eqSymm.eqTrans Prf.hyp0))) hs hn

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowSpanWeight
