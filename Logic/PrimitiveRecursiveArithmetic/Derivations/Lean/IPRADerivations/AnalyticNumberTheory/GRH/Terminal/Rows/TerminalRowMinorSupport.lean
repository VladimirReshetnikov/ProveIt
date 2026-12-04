import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.TerminalRowMinor
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.TerminalRowIncreasing
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.TerminalRowExtensionBound

/-!
# The support of nonzero terminal row minors

Read each increasing word at most once and keep it exactly when its
actual selected minor is nonzero. An attained representative of the
ordered extension count passes this test, so its natural row-product
weight is included in the determinant support sum.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowMinorSupport

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianScalarDeterminant (scalarDet)
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero)
open LeanProofs.IPRA.Foundations.RuntimePermutationFactorialBound (factorial)
open LeanProofs.IPRA.Foundations.BoundedReflection (one_ne_zero)
open TerminalRowMultiplicity (digitRows subst_digitRows rankedWord rowBase rowLength choiceRows choiceBound)
open TerminalRowIncreasing (increasingRows increasingWordBit subst_increasingWordBit increasing_rows_bit_cases
  increasing_word_bit_reflection ranked_word_increasing_bit)
open TerminalRowGrouping (distinctChoices distinct_choices_at canonicalWeight represented
  represented_cases representativePreimage represented_preimage representativeWeightB representative_weight_at)
open TerminalRowMinor (rowMinor minorNonzeroBit subst_minorNonzeroBit
  minor_nonzero_reflection nonvanishingChoices subst_nonvanishingChoices represented_minor_nonzero
  distinct_choices_of_nonvanishing)
open TerminalRowOrdering (rowProduct)
open TerminalRowExtensionBound (selectionData selectionMask prefixWeight extension_product_le_representative_mass)
open TerminalRowWeights (extensions)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The bit for a strictly increasing word whose actual row minor is nonzero. -/
def minorSupportBit (A b N j : PTm n) : PTm n :=
  increasingWordBit b N j * minorNonzeroBit A (digitRows b N j) N

ipra_subst minorSupportBit [subst_increasingWordBit, subst_minorNonzeroBit, subst_digitRows]

/-- The test recognizes exactly the increasing words with nonzero minor. -/
theorem minor_support_reflection (A b N j : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (minorSupportBit A b N j ≐ one)
      (increasingRows (digitRows b N j) N ⋏
        neg (scalarDet (rowMinor A (digitRows b N j) N) N ≐ qzero)) := by
  let inc := increasingWordBit b N j
  let nz := minorNonzeroBit A (digitRows b N j) N
  let Δ := (minorSupportBit A b N j ≐ one) :: Γ
  have product : Δ ⊢[PRAAx] inc * nz ≐ one := Prf.hyp0
  have increasing : Δ ⊢[PRAAx] inc ≐ one :=
    .orE (increasing_rows_bit_cases (digitRows b N j) N)
      (one_ne_zero _ (product.wk.eqSymm.eqTrans (mul_eq_zero_of_left Prf.hyp0))) Prf.hyp0
  have nonzero : Δ ⊢[PRAAx] nz ≐ one :=
    (one_mul nz).eqSymm.eqTrans ((congrMul increasing.eqSymm (.eqRefl _)).eqTrans product)
  refine .andI (.impI (.andI ?_ ?_)) (.impI ?_)
  · exact .impE (increasing_word_bit_reflection b N j).andE₁ increasing
  · exact (minor_nonzero_reflection A (digitRows b N j) N).iffMp nonzero
  have both : _ :: Γ ⊢[PRAAx] increasingRows (digitRows b N j) N ⋏
      neg (scalarDet (rowMinor A (digitRows b N j) N) N ≐ qzero) := Prf.hyp0
  have left := Prf.impE (increasing_word_bit_reflection b N j).andE₂ both.andE₁
  have right := (minor_nonzero_reflection A (digitRows b N j) N).iffMpr both.andE₂
  exact (congrMul left right).eqTrans (one_mul one)

private theorem represented_support (c : PTm 2) {A y j : PTm n}
    (hb : Γ ⊢[PRAAx] le one (rowBase y)) (hd : Γ ⊢[PRAAx] distinctChoices c y)
    (hn : Γ ⊢[PRAAx] nonvanishingChoices c A y) (on : Γ ⊢[PRAAx] represented c y j ≐ one) :
    Γ ⊢[PRAAx] minorSupportBit A (rowBase y) (rowLength y) j ≐ one := by
  let i := representativePreimage c y j
  have hit := represented_preimage c on
  have distinctAt := distinct_choices_at c hd hit.andE₁ hit.andE₂.andE₁
  have increasing := ranked_word_increasing_bit hb distinctAt
  have same : Γ ⊢[PRAAx]
      increasingWordBit (rowBase y) (rowLength y) (rankedWord (rowBase y) (rowLength y) i) ≐
        increasingWordBit (rowBase y) (rowLength y) j := by
    ipra_congr (increasingWordBit (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl (rowBase y), .eqRefl (rowLength y), hit.andE₂.andE₂] using [subst_increasingWordBit]
  have nonzero := (minor_nonzero_reflection A (choiceRows y j) (rowLength y)).iffMpr
    (represented_minor_nonzero c hb hd hn on)
  exact (congrMul (same.eqSymm.eqTrans increasing) nonzero).eqTrans (one_mul one)

/-- Weight of a presented nonzero increasing minor. The data argument is `⟨A,y⟩`. -/
def minorSupportWeightB (w : PTm 2) : PTm 2 :=
  canonicalWeight w (sndT (var 1)) (var 0) *
    minorSupportBit (fstT (var 1)) (rowBase (sndT (var 1))) (rowLength (sndT (var 1))) (var 0)

/-- Read the weight actually contributed by a bounded word to the minor support. -/
theorem support_weight_at (w : PTm 2) (A y j : PTm n) :
    Γ ⊢[PRAAx] inst2 (minorSupportWeightB w) j (pairT A y) ≐
      canonicalWeight w y j * minorSupportBit A (rowBase y) (rowLength y) j := by
  show Γ ⊢[PRAAx] Syn.subst ![j, pairT A y] (minorSupportWeightB w) ≐ _
  simp only [minorSupportWeightB, PTm.subst_mul, rowProduct, subst_ap2, subst_pairT,
    subst_fstT, subst_sndT, subst_digitRows, subst_minorSupportBit,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  let Y := sndT (pairT A y)
  have data : Γ ⊢[PRAAx] Y ≐ y := snd_pair A y
  have bEq := congrFst data
  have nEq := congrFst (congrSnd data)
  have extraEq := congrSnd (congrSnd data)
  have rowsEq : Γ ⊢[PRAAx] choiceRows Y j ≐ choiceRows y j := by
    ipra_congr (digitRows (var 0) (var 1) (var 2) : PTm 3)
      with [bEq, nEq, .eqRefl j] using [subst_digitRows]
  have massEq : Γ ⊢[PRAAx] canonicalWeight w Y j ≐ canonicalWeight w y j :=
    congrAp2 _ nEq (congrPairT rowsEq extraEq)
  have testEq : Γ ⊢[PRAAx] minorSupportBit (fstT (pairT A y)) (rowBase Y) (rowLength Y) j ≐
      minorSupportBit A (rowBase y) (rowLength y) j := by
    ipra_congr (minorSupportBit (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [fst_pair A y, bEq, nEq, .eqRefl j] using [subst_minorSupportBit]
  exact congrMul massEq testEq

private theorem representative_le_support (c w : PTm 2) {A y j : PTm n}
    (hb : Γ ⊢[PRAAx] le one (rowBase y)) (hd : Γ ⊢[PRAAx] distinctChoices c y)
    (hn : Γ ⊢[PRAAx] nonvanishingChoices c A y) :
    Γ ⊢[PRAAx] le (inst2 (representativeWeightB c w) j y)
      (inst2 (minorSupportWeightB w) j (pairT A y)) := by
  rw [representative_weight_at]
  refine le_congr (.eqRefl _) (support_weight_at w A y j).eqSymm ?_
  refine .orE (represented_cases c y j) ?_ ?_
  · exact le_congr (mul_eq_zero_of_right Prf.hyp0).eqSymm (.eqRefl _) (zero_le _)
  · have on : (represented c y j ≐ one) :: Γ ⊢[PRAAx] represented c y j ≐ one := Prf.hyp0
    have support := represented_support c (A := A) hb.wk hd.wk hn.wk on
    exact le_congr (congrMul (.eqRefl _) (on.eqTrans support.eqSymm)).eqSymm (.eqRefl _) (le_refl _)

/-- The attained increasing representatives contribute at most the full increasing nonzero
minor support mass. Every term in the latter sum is tested by its actual determinant. -/
theorem representative_mass_le_minor_support (c w : PTm 2) (A y : PTm n)
    (hb : Γ ⊢[PRAAx] le one (rowBase y)) (hd : Γ ⊢[PRAAx] distinctChoices c y)
    (hn : Γ ⊢[PRAAx] nonvanishingChoices c A y) :
    Γ ⊢[PRAAx] le (ap2 (sumF (representativeWeightB c w)) (choiceBound y) y)
      (ap2 (sumF (minorSupportWeightB w)) (choiceBound y) (pairT A y)) := by
  refine sum_le_params _ _ _ _ _ (.allI (.impI ?_))
  rw [shift_pairT]
  have base' : Γ.map Fm.shift ⊢[PRAAx] le one (rowBase (Syn.shift y)) := by
    simpa only [Syn.shift, subst_fstT] using Order.shift_one_le hb
  have distinct' : Γ.map Fm.shift ⊢[PRAAx] distinctChoices c (Syn.shift y) := by
    simpa only [Fm.shift, Syn.shift, TerminalRowGrouping.subst_distinctChoices] using hd.shift
  have nonzero' : Γ.map Fm.shift ⊢[PRAAx] nonvanishingChoices c (Syn.shift A) (Syn.shift y) := by
    simpa only [Fm.shift, Syn.shift, subst_nonvanishingChoices] using hn.shift
  exact representative_le_support c w (j := var 0) base'.wk distinct'.wk nonzero'.wk

/-- The certified product of extension lower bounds is at most the factorial times the
once-counted support of nonzero increasing minors of the presented table. -/
theorem extension_product_le_minor_support (valid : PTm 3) (w bounds : PTm 2) (A b N x : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (h0 : Γ ⊢[PRAAx] neg (inst3 valid zero zero x ≐ zero))
    (hs : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      extensions (prefixWeight valid w) bounds (var 0) (Syn.shift b) (Syn.shift (pairT b x))))
    (hd : Γ ⊢[PRAAx] distinctChoices (selectionMask valid) (selectionData b N x))
    (hn : Γ ⊢[PRAAx] nonvanishingChoices (selectionMask valid) A (selectionData b N x)) :
    Γ ⊢[PRAAx] le (ap2 (prodF bounds) N (pairT b (pairT b x)))
      (factorial N * ap2 (sumF (minorSupportWeightB w)) (pw b N) (pairT A (selectionData b N x))) := by
  let y := selectionData b N x
  have bEq : Γ ⊢[PRAAx] rowBase y ≐ b := fst_pair _ _
  have nEq : Γ ⊢[PRAAx] rowLength y ≐ N := (congrFst (snd_pair _ _)).eqTrans (fst_pair _ _)
  have horizon := congrAp2 powF nEq bEq
  have hBase := le_congr (.eqRefl _) bEq.eqSymm hb
  have step := representative_mass_le_minor_support (selectionMask valid) w A y hBase hd hn
  have aligned := le_congr (congrAp2 _ horizon (.eqRefl _)) (congrAp2 _ horizon (.eqRefl _)) step
  exact le_trans (extension_product_le_representative_mass valid w bounds b N x hb h0 hs hd)
    (mul_le_mul_left (factorial N) aligned)

/-- Nonvanishing of the active terminal minors suffices for the extension product bound. -/
theorem extension_product_le_minor_support_of_nonvanishing (valid : PTm 3) (w bounds : PTm 2)
    (A b N x : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (h0 : Γ ⊢[PRAAx] neg (inst3 valid zero zero x ≐ zero))
    (hs : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      extensions (prefixWeight valid w) bounds (var 0) (Syn.shift b) (Syn.shift (pairT b x))))
    (hn : Γ ⊢[PRAAx] nonvanishingChoices (selectionMask valid) A (selectionData b N x)) :
    Γ ⊢[PRAAx] le (ap2 (prodF bounds) N (pairT b (pairT b x)))
      (factorial N * ap2 (sumF (minorSupportWeightB w)) (pw b N) (pairT A (selectionData b N x))) :=
  extension_product_le_minor_support valid w bounds A b N x hb h0 hs
    (distinct_choices_of_nonvanishing (selectionMask valid) hn) hn

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowMinorSupport
