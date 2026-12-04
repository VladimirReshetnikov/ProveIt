import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.TerminalRowChild
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.TerminalRowSpanExtension

/-!
# Cumulative validity of terminal row selections

The least significant digit is the most recently selected row. At each
position, test that row against the older rows still in the radix quotient.
The product starts at one and adding a child multiplies it by the
extension indicator for the new row.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowSpanPath

open_ipra exports
open TerminalRowMultiplicity (digitRows subst_digitRows)
open TerminalRowChild (child_coef_zero child_coef_succ)
open TerminalRowSpanExtension (rowExtensionBit subst_rowExtensionBit row_extension_bit_of_visible row_extension_bit_cases)
open TerminalRowMinor (rowSelectionTable)
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero)
open LeanProofs.IPRA.Analysis.GaussianRationalRowElimination (nullRows)
open LeanProofs.IPRA.Analysis.GaussianRationalRowSpan (vectorDot)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.BoundedReflection (allB all_cases inst2_sgB sgB)
open LeanProofs.IPRA.Signum (sg_zero sg_succ)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def stage (A b N R v i : PTm n) : PTm n :=
  rowExtensionBit A (digitRows b (monus R (succ i)) (quo v (pw b (succ i))))
    (monus R (succ i)) N (coef b v i)

ipra_subst stage [subst_rowExtensionBit, subst_digitRows, coef, quo, rem, pw, subst_ap2]

private def pathData (A b N R v : PTm n) : PTm n := pairT A (pairT b (pairT N (pairT R v)))

ipra_subst pathData [subst_pairT]

private def stageB : PTm 2 :=
  stage (fstT (var 1)) (fstT (sndT (var 1))) (fstT (sndT (sndT (var 1))))
    (fstT (sndT (sndT (sndT (var 1))))) (sndT (sndT (sndT (sndT (var 1))))) (var 0)

private theorem stage_at (A b N R v i : PTm n) :
    Γ ⊢[PRAAx] inst2 stageB i (pathData A b N R v) ≐ stage A b N R v i := by
  show Γ ⊢[PRAAx] Syn.subst ![i, pathData A b N R v] stageB ≐ _
  simp only [stageB, subst_stage, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  let d := pathData A b N R v
  change Γ ⊢[PRAAx] stage (fstT d) (fstT (sndT d)) (fstT (sndT (sndT d)))
    (fstT (sndT (sndT (sndT d)))) (sndT (sndT (sndT (sndT d)))) i ≐ _
  have first : Γ ⊢[PRAAx] fstT d ≐ A := fst_pair _ _
  have inner : Γ ⊢[PRAAx] sndT d ≐ pairT b (pairT N (pairT R v)) := snd_pair _ _
  have next := (congrSnd inner).eqTrans (snd_pair b (pairT N (pairT R v)))
  have last := (congrSnd next).eqTrans (snd_pair N (pairT R v))
  ipra_congr (stage (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [first, (congrFst inner).eqTrans (fst_pair _ _), (congrFst next).eqTrans (fst_pair _ _),
      (congrFst last).eqTrans (fst_pair _ _), (congrSnd last).eqTrans (snd_pair _ _), .eqRefl i]
    using [subst_stage]

/-- The primitive-recursive product of the actual extension bits along the word. -/
def pathValid (A b N R v : PTm n) : PTm n := ap2 (prodF stageB) R (pathData A b N R v)

ipra_subst pathValid [subst_ap2, subst_pathData]

/-- The empty path is valid. -/
theorem path_zero (A b N v : PTm n) : Γ ⊢[PRAAx] pathValid A b N zero v ≐ one :=
  prod_zero stageB _

/-- The cumulative validity is a bit, since each exact span test is a bit. -/
theorem path_cases (A b N R v : PTm n) :
    Γ ⊢[PRAAx] (pathValid A b N R v ≐ zero) ⋎ (pathValid A b N R v ≐ one) := by
  let d := pathData A b N R v
  have reflect : Γ ⊢[PRAAx] pathValid A b N R v ≐ allB stageB R d := by
    refine prod_congr_bounded stageB (sgB stageB) d d R (.allI (.impI ?_))
    simp only [inst2_sgB, d, Syn.shift, subst_pathData]
    let A' := Syn.shift A
    let b' := Syn.shift b
    let N' := Syn.shift N
    let R' := Syn.shift R
    let v' := Syn.shift v
    let i : PTm (n+1) := var 0
    let s := stage A' b' N' R' v' i
    let Δ := lt (var 0) R' :: Γ.map Fm.shift
    have read := stage_at (Γ := Δ) A' b' N' R' v' i
    have idempotent : Δ ⊢[PRAAx] s ≐ LeanProofs.IPRA.Signum.sg s := by
      refine .orE (row_extension_bit_cases A' (digitRows b' (monus R' (succ i)) (quo v' (pw b' (succ i))))
        (monus R' (succ i)) N' (coef b' v' i)) ?_ ?_
      · have off : (s ≐ zero) :: Δ ⊢[PRAAx] s ≐ zero := Prf.hyp0
        exact off.eqTrans (((Common.congrSg off).eqTrans sg_zero).eqSymm)
      · have on : (s ≐ one) :: Δ ⊢[PRAAx] s ≐ one := Prf.hyp0
        exact on.eqTrans (((Common.congrSg on).eqTrans (sg_succ zero)).eqSymm)
    exact read.eqTrans (idempotent.eqTrans (Common.congrSg read.eqSymm))
  exact .orE (all_cases stageB R d) (.orI₁ (reflect.wk.eqTrans Prf.hyp0))
    (.orI₂ (reflect.wk.eqTrans Prf.hyp0))

private theorem stage_congr {A N b R T u v r s : PTm n}
    (depth : Γ ⊢[PRAAx] R ≐ T) (word : Γ ⊢[PRAAx] u ≐ v) (digit : Γ ⊢[PRAAx] r ≐ s) :
    Γ ⊢[PRAAx] rowExtensionBit A (digitRows b R u) R N r ≐ rowExtensionBit A (digitRows b T v) T N s := by
  ipra_congr (rowExtensionBit (var 0) (digitRows (var 1) (var 2) (var 3))
    (var 2) (var 4) (var 5) : PTm 6)
    with [.eqRefl A, .eqRefl b, depth, word, .eqRefl N, digit]
    using [subst_rowExtensionBit, subst_digitRows]

private theorem stage_child_zero (A N R v : PTm n) {b r : PTm n}
    (hb : Γ ⊢[PRAAx] le one b) (hr : Γ ⊢[PRAAx] lt r b) :
    Γ ⊢[PRAAx] stage A b N (succ R) (v*b+r) zero ≐ rowExtensionBit A (digitRows b R v) R N r := by
  have depth := (succ_monus_succ (Γ := Γ) R zero).eqTrans (monus_zero R)
  have power : Γ ⊢[PRAAx] pw b one ≐ b :=
    (pw_succ b zero).eqTrans ((congrMul (pw_zero b) (.eqRefl b)).eqTrans (one_mul b))
  have word := (congrAp2 quoF (.eqRefl (v*b+r)) power).eqTrans
    (BlockSum.qr_block (i := v) (Common.pos_of_one_le hb) hr).andE₁
  exact stage_congr depth word (child_coef_zero v hb hr)

private theorem stage_child_succ (A N R v i : PTm n) {b r : PTm n}
    (hb : Γ ⊢[PRAAx] le one b) (hr : Γ ⊢[PRAAx] lt r b) :
    Γ ⊢[PRAAx] stage A b N (succ R) (v*b+r) (succ i) ≐ stage A b N R v i := by
  let d := pw b (succ i)
  let t := v*b+r
  have bPos := Common.pos_of_one_le hb
  have dPos := Common.pos_of_one_le (pw_one_le hb (succ i))
  have power : Γ ⊢[PRAAx] pw b (succ (succ i)) ≐ b*d :=
    (pw_succ b (succ i)).eqTrans (mul_comm d b)
  have word := (congrAp2 quoF (.eqRefl t) power).eqTrans
    ((Division.div_mod_mul (x := t) bPos dPos).andE₁.eqTrans
      (congrAp2 quoF (BlockSum.qr_block (i := v) bPos hr).andE₁ (.eqRefl d)))
  exact stage_congr (succ_monus_succ R (succ i)) word (child_coef_succ v i hb hr)

/-- Adding the actual radix child tests just its new row and preserves the earlier factors. -/
theorem path_child (A N R v : PTm n) {b r : PTm n}
    (hb : Γ ⊢[PRAAx] le one b) (hr : Γ ⊢[PRAAx] lt r b) :
    Γ ⊢[PRAAx] pathValid A b N (succ R) (v*b+r) ≐
      rowExtensionBit A (digitRows b R v) R N r * pathValid A b N R v := by
  let d := pathData A b N (succ R) (v*b+r)
  have head : Γ ⊢[PRAAx] ap2 (prodF stageB) one d ≐ rowExtensionBit A (digitRows b R v) R N r := by
    refine (prod_succ stageB zero d).eqTrans ?_
    exact (congrMul (prod_zero stageB d) ((stage_at A b N (succ R) (v*b+r) zero).eqTrans
      (stage_child_zero A N R v hb hr))).eqTrans (one_mul _)
  have tail : Γ ⊢[PRAAx] ap2 (prodF (offB stageB)) R (pairT one d) ≐ pathValid A b N R v := by
    unfold pathValid
    refine prod_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    simp only [d, inst2_offB, Syn.shift, subst_pairT, subst_pathData, PTm.subst_mul, PTm.subst_add,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
    have atSucc : lt (var 0) (Syn.shift R) :: Γ.map Fm.shift ⊢[PRAAx]
        fstT (pairT one (pathData (Syn.shift A) (Syn.shift b) (Syn.shift N) (succ (Syn.shift R))
          (Syn.shift v * Syn.shift b + Syn.shift r))) + var 0 ≐ succ (var 0) :=
      (congrAdd (fst_pair _ _) (.eqRefl _)).eqTrans ((add_comm _ _).eqTrans (succ_eq_add_one _).eqSymm)
    exact (congrInst2 stageB atSucc (snd_pair one _)).eqTrans
      ((stage_at (Syn.shift A) (Syn.shift b) (Syn.shift N) (succ (Syn.shift R))
        (Syn.shift v * Syn.shift b + Syn.shift r) (succ (var 0))).eqTrans
        ((stage_child_succ (Syn.shift A) (Syn.shift N) (Syn.shift R) (Syn.shift v) (var 0)
          (Order.shift_one_le hb).wk (Order.shift_lt hr).wk).eqTrans
          (stage_at (Syn.shift A) (Syn.shift b) (Syn.shift N) (Syn.shift R) (Syn.shift v) (var 0)).eqSymm))
  have splitAtOne := (succ_eq_add_one (Γ := Γ) R).eqTrans (add_comm _ _)
  exact (congrAp2 (prodF stageB) splitAtOne (.eqRefl d)).eqTrans
    ((Foundations.MixedRadix.prod_split stageB one R d).eqTrans (congrMul head tail))

/-- A row visible to a null vector extends any valid parent path. -/
theorem path_child_of_visible (A N R v l : PTm n) {b r : PTm n}
    (hb : Γ ⊢[PRAAx] le one b) (hr : Γ ⊢[PRAAx] lt r b)
    (parent : Γ ⊢[PRAAx] pathValid A b N R v ≐ one)
    (kernel : Γ ⊢[PRAAx] nullRows (rowSelectionTable A (digitRows b R v) R N) R N l)
    (visible : Γ ⊢[PRAAx] neg (vectorDot N (entry A r) l ≐ qzero)) :
    Γ ⊢[PRAAx] pathValid A b N (succ R) (v*b+r) ≐ one :=
  (path_child A N R v hb hr).eqTrans
    ((congrMul (row_extension_bit_of_visible A (digitRows b R v) R N r l kernel visible) parent).eqTrans
      (one_mul one))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowSpanPath
