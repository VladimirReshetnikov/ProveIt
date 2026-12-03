import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalPermutationSum

/-!
# Bounded Gaussian sum reindexing with zero extension

Out-of-range values of either index map represent absent terms.
The crossed equations below are a partial inverse law on the two
different index intervals. The actual Gaussian incidence sum gives
the same result when summed in either order.
-/

namespace LeanProofs.IPRA.Analysis.GaussianRationalPartialReindex

open_ipra exports
open GaussianRationalHorner (qzero)
open GaussianTranslatedNonconstant (recode recode_canonical recode_congr subst_recode)
open GaussianRationalMonicReconstruction
  (spike spikeSum spike_hit spike_miss spike_body_at spike_sum active_on active_off subst_spikeData)
open GaussianRationalPermutationSum (incidenceBody incidence_row inst3_incidenceBody recodeBody inst2_recodeBody sum_recode)
open GaussianRationalFubini (rowFirst columnFirst rowSumBody columnSumBody row_sum_at column_sum_at column_entry)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def inverseFrom (p q : PTm 2) (N x i : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶ Fm.iff
    (inst2 p (Syn.shift i) (Syn.shift x) ≐ var 0)
    (inst2 q (var 0) (Syn.shift x) ≐ Syn.shift i))

ipra_subst inverseFrom [Fm.iff, subst_inst2, Syn.subst_shift, Syn.shift_subst]

/-- Bounded indices are related by exactly the same equality from either side. -/
def crossed (p q : PTm 2) (M N x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift M) ⟶ inverseFrom p q (Syn.shift N) (Syn.shift x) (var 0))

ipra_subst crossed [subst_inverseFrom, Syn.subst_shift, Syn.shift_subst]

/-- A source index whose image is outside the destination interval contributes zero. -/
def rowSupport (f p : PTm 2) (M N x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift M) ⟶ le (Syn.shift N) (inst2 p (var 0) (Syn.shift x)) ⟶
    recode (inst2 f (var 0) (Syn.shift x)) ≐ qzero)

ipra_subst rowSupport [subst_inst2, subst_recode, Syn.subst_shift, Syn.shift_subst]

/-- A destination reads its bounded inverse image and is zero when it has none. -/
def columnSupport (f g q : PTm 2) (M N x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    ((lt (inst2 q (var 0) (Syn.shift x)) (Syn.shift M) ⟶
      recode (inst2 f (inst2 q (var 0) (Syn.shift x)) (Syn.shift x)) ≐ recode (inst2 g (var 0) (Syn.shift x))) ⋏
     (le (Syn.shift M) (inst2 q (var 0) (Syn.shift x)) ⟶ recode (inst2 g (var 0) (Syn.shift x)) ≐ qzero)))

ipra_subst columnSupport [subst_inst2, subst_recode, Syn.subst_shift, Syn.shift_subst]

private theorem crossed_at (p q : PTm 2) (M N x i j : PTm n)
    (h : Γ ⊢[PRAAx] crossed p q M N x) (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] Fm.iff (inst2 p i x ≐ j) (inst2 q j x ≐ i) := by
  have row : Γ ⊢[PRAAx] lt i M ⟶ inverseFrom p q N x i := by
    ipra_simpa_inst [crossed, Fm.subst_imp, subst_lt, subst_inverseFrom] using h.allE i
  have cell : Γ ⊢[PRAAx] lt j N ⟶ Fm.iff (inst2 p i x ≐ j) (inst2 q j x ≐ i) := by
    ipra_simpa_inst [inverseFrom, Fm.iff, Fm.subst_imp, Fm.subst_and, Fm.subst_eq, subst_lt, subst_inst2]
      using (Prf.impE row hi).allE j
  exact .impE cell hj

private theorem column_entry_as_spike (f p q : PTm 2) (M N x i j : PTm n)
    (h : Γ ⊢[PRAAx] crossed p q M N x) (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] spike (inst2 p i x) (recode (inst2 f i x)) j ≐
      spike (inst2 q j x) (recode (inst2 f (inst2 q j x) x)) i := by
  have eq := crossed_at p q M N x i j h hi hj
  refine .orE (eq_or_ne i (inst2 q j x)) ?_ ?_
  · exact (spike_hit _ _ _ (eq.wk.iffMpr Prf.hyp0.eqSymm).eqSymm).eqTrans
      ((recode_congr (congrInst2 f Prf.hyp0 (.eqRefl _))).eqTrans (spike_hit _ _ _ Prf.hyp0).eqSymm)
  · have miss : neg (i ≐ inst2 q j x) :: Γ ⊢[PRAAx] neg (j ≐ inst2 p i x) :=
      .impI (.impE Prf.hyp1 ((eq.wk.wk.iffMp Prf.hyp0.eqSymm).eqSymm))
    exact (spike_miss _ _ _ miss).eqTrans (spike_miss _ _ _ Prf.hyp0).eqSymm

private theorem column_spike (f p q : PTm 2) (M N x j : PTm n)
    (h : Γ ⊢[PRAAx] crossed p q M N x) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] GaussianRationalFubini.column (incidenceBody f p) j M x ≐
      spikeSum (inst2 q j x) (recode (inst2 f (inst2 q j x) x)) M := by
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift M) :: Γ.map Fm.shift
  have hs : Γ.map Fm.shift ⊢[PRAAx] crossed p q (Syn.shift M) (Syn.shift N) (Syn.shift x) := by
    simpa only [Fm.shift, Syn.shift, subst_crossed] using h.shift
  have read := column_entry (Γ := Δ) (incidenceBody f p) (var 0) (Syn.shift j) (Syn.shift x)
  rw [inst3_incidenceBody] at read
  have entries := column_entry_as_spike f p q (Syn.shift M) (Syn.shift N) (Syn.shift x)
    (var 0) (Syn.shift j) hs.wk Prf.hyp0 (Order.shift_lt hj).wk
  simpa only [Δ, Syn.shift, subst_pairT, subst_spikeData, GaussianTranslatedNonconstant.subst_recode, subst_inst2]
    using read.eqTrans (entries.eqTrans (spike_body_at _ _ _).eqSymm)

private theorem rows_total (f p : PTm 2) (M N x : PTm n)
    (h : Γ ⊢[PRAAx] rowSupport f p M N x) :
    Γ ⊢[PRAAx] rowFirst (incidenceBody f p) M N x ≐ GaussianRationalFiniteSum.sum f M x := by
  refine (GaussianRationalFiniteSum.sum_congr_bounded (rowSumBody (incidenceBody f p))
    (recodeBody f) M (pairT N x) x (.allI (.impI ?_))).eqTrans (sum_recode f M x)
  rw [inst2_recodeBody, shift_pairT]
  let i : PTm (n + 1) := var 0
  let y := Syn.shift x
  let N' := Syn.shift N
  let Δ := lt i (Syn.shift M) :: Γ.map Fm.shift
  have stop : Δ ⊢[PRAAx] le N' (inst2 p i y) ⟶ recode (inst2 f i y) ≐ qzero :=
    .impE h.allOpen.wk Prf.hyp0
  have e := (row_sum_at (Γ := Δ) (incidenceBody f p) i N' y).eqTrans
    ((incidence_row f p N' y i).eqTrans (spike_sum _ _ _ (recode_canonical _)))
  exact e.eqTrans (.orE (lt_or_le (inst2 p i y) N')
    (active_on _ _ _ Prf.hyp0)
    ((active_off _ _ _ Prf.hyp0).eqTrans (Prf.impE stop.wk Prf.hyp0).eqSymm))

private theorem columns_total (f g p q : PTm 2) (M N x : PTm n)
    (h : Γ ⊢[PRAAx] crossed p q M N x) (hg : Γ ⊢[PRAAx] columnSupport f g q M N x) :
    Γ ⊢[PRAAx] columnFirst (incidenceBody f p) M N x ≐ GaussianRationalFiniteSum.sum g N x := by
  refine (GaussianRationalFiniteSum.sum_congr_bounded (columnSumBody (incidenceBody f p))
    (recodeBody g) N (pairT M x) x (.allI (.impI ?_))).eqTrans (sum_recode g N x)
  rw [inst2_recodeBody, shift_pairT]
  let j : PTm (n + 1) := var 0
  let y := Syn.shift x
  let M' := Syn.shift M
  let N' := Syn.shift N
  let Δ := lt j N' :: Γ.map Fm.shift
  have hs : Γ.map Fm.shift ⊢[PRAAx] crossed p q M' N' y := by
    simpa only [Fm.shift, Syn.shift, subst_crossed, M', N', y] using h.shift
  have hj : Δ ⊢[PRAAx] lt j N' := Prf.hyp0
  have read := Prf.impE hg.allOpen.wk hj
  have e := (column_sum_at (Γ := Δ) (incidenceBody f p) j M' y).eqTrans
    ((column_spike f p q M' N' y j hs.wk hj).eqTrans (spike_sum _ _ _ (recode_canonical _)))
  exact e.eqTrans (.orE (lt_or_le (inst2 q j y) M')
    ((active_on _ _ _ Prf.hyp0).eqTrans (Prf.impE read.andE₁.wk Prf.hyp0))
    ((active_off _ _ _ Prf.hyp0).eqTrans (Prf.impE read.andE₂.wk Prf.hyp0).eqSymm))

/-- The actual finite Gaussian sums agree under the presented partial bijection. -/
theorem partial_reindex_sum (f g p q : PTm 2) (M N x : PTm n)
    (h : Γ ⊢[PRAAx] crossed p q M N x) (hf : Γ ⊢[PRAAx] rowSupport f p M N x)
    (hg : Γ ⊢[PRAAx] columnSupport f g q M N x) :
    Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum f M x ≐ GaussianRationalFiniteSum.sum g N x :=
  (rows_total f p M N x hf).eqSymm.eqTrans
    ((GaussianRationalFubini.fubini (incidenceBody f p) M N x).eqTrans (columns_total f g p q M N x h hg))

end LeanProofs.IPRA.Analysis.GaussianRationalPartialReindex
