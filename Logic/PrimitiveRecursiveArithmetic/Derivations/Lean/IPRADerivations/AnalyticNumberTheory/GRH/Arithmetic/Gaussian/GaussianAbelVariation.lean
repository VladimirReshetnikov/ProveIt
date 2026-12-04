import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.ComplexQuarticShellTail
import IPRADerivations.Analysis.FiniteOperations.FiniteSums.GaussianPositiveRadiusFiniteSum

/-!
# Finite Gaussian summation by parts with explicit error

A bound on all live character prefixes and a descending natural
profile for the sampled weight differences control the Abel sum.
The same theorem applies to any finite Gaussian rational sequence
whose complete sum vanishes.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.GaussianAbelVariation

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexQuarticAbel (productBody dropBody drop_at finite_abel_eq)
open ComplexQuarticShellTail (monotoneDropRows subst_monotoneDropRows monotone_drop_row_at sum_bound_of_monotone_drops)
open GaussianRationalFiniteSum (sum sum_canonical subst_sum)
open GaussianRationalHorner (qzero positive_product)
open GaussianRationalMetric (bounded qsub subst_bounded subst_qsub)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qmul_zero_left qzero_add)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def prefixRadius (c : PTm 2) (N x R E : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift N) ⟶
    bounded (sum c (succ (var 0)) (Syn.shift x)) (Syn.shift R) (Syn.shift E))

ipra_subst prefixRadius [Syn.subst_shift, Syn.shift_subst]

def weightDifference (g : PTm 2) : PTm 2 :=
  qsub g (inst2 g (succ (var 0)) (var 1))

theorem weight_at (g : PTm 2) (i x : PTm n) :
    inst2 (weightDifference g) i x = qsub (inst2 g i x) (inst2 g (succ i) x) := by
  change Syn.subst ![i,x] (weightDifference g) = _
  simp only [weightDifference, subst_qsub, subst_inst2, ConciseIPRA.PTm.subst_succ,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rfl

theorem prefix_at (c : PTm 2) (N x R E i : PTm n)
    (h : Γ ⊢[PRAAx] prefixRadius c N x R E) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] bounded (sum c (succ i) x) R E := by
  have rule : Γ ⊢[PRAAx] lt i N ⟶ bounded (sum c (succ i) x) R E := by
    have b := h.allE i
    simpa only [prefixRadius, Fm.subst_imp, subst_lt, subst_sum, subst_bounded,
      ConciseIPRA.PTm.subst_succ, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using b
  exact .impE rule hi

/-- The weighted finite sum has an explicit bound when its unweighted
boundary term vanishes and the weight differences have a summable budget. -/
theorem zero_boundary_scaled_bound (c g v : PTm 2) (N x y R E P C D : PTm n)
    (hE : Γ ⊢[PRAAx] le one E) (hD : Γ ⊢[PRAAx] le one D)
    (hzero : Γ ⊢[PRAAx] sum c N x ≐ qzero)
    (hPrefix : Γ ⊢[PRAAx] prefixRadius c N x R E)
    (hDrops : Γ ⊢[PRAAx] monotoneDropRows (weightDifference g) v N x y P C D) :
    Γ ⊢[PRAAx] bounded (sum (productBody c g) N x)
      (R*P*monus (inst2 v zero y) (inst2 v N y)+N*(R*C)) (E*D) := by
  have hRows : Γ ⊢[PRAAx] monotoneDropRows (dropBody c g) v N x y (R*P) (R*C) (E*D) := by
    refine .allI (.impI ?_)
    let Δ := Γ.map Fm.shift
    let sh (a : PTm n) := Syn.shift a
    let i : PTm (n+1) := var 0
    let Δi := lt i (sh N) :: Δ
    have hs : Δ ⊢[PRAAx] prefixRadius c (sh N) (sh x) (sh R) (sh E) := by
      simpa only [Δ,sh,Fm.shift,subst_prefixRadius,Syn.shift] using hPrefix.shift
    have hw : Δ ⊢[PRAAx] monotoneDropRows (weightDifference g) v
        (sh N) (sh x) (sh y) (sh P) (sh C) (sh D) := by
      simpa only [Δ,sh,Fm.shift,subst_monotoneDropRows,Syn.shift,one,
        ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using hDrops.shift
    have hi : Δi ⊢[PRAAx] lt i (sh N) := Prf.hyp0
    have hg := monotone_drop_row_at (weightDifference g) v _ _ _ _ _ _ i hw.wk hi
    have hc := prefix_at c _ _ _ _ i hs.wk hi
    have denE : Δi ⊢[PRAAx] le one (sh E) := (Order.shift_one_le hE).wk
    have denD : Δi ⊢[PRAAx] le one (sh D) := (Order.shift_one_le hD).wk
    have prod : Δi ⊢[PRAAx] bounded (inst2 (dropBody c g) i (sh x))
        (sh R*sh P*monus (inst2 v i (sh y)) (inst2 v (succ i) (sh y))+sh R*sh C) (sh E*sh D) := by
      rw [drop_at, ← weight_at g]
      exact bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _)
        (bounded_product _ _ _ _ _ _ denE denD hc hg.andE₂.andE₂)
    simpa only [Δi,Δ,sh,Syn.shift,i,LeanProofs.IPRA.PTm.subst_mul] using
      (Prf.andI hg.andE₁ (Prf.andI hg.andE₂.andE₁ prod))
  have hb := sum_bound_of_monotone_drops (dropBody c g) v N x y (R*P) (R*C) (E*D)
    (positive_product _ _ hE hD) hRows
  have he := (finite_abel_eq c g x N).eqTrans
    ((qadd_congr ((qmul_congr hzero (.eqRefl _)).eqTrans (qmul_zero_left _)) (.eqRefl _)).eqTrans
      (qzero_add _ (sum_canonical _ _ _)))
  exact bound_congr he.eqSymm (.eqRefl _) (.eqRefl _) hb

/-- Unit-slope specialization of the Abel bound. -/
theorem zero_boundary_bound (c g v : PTm 2) (N x y R E C D : PTm n)
    (hE : Γ ⊢[PRAAx] le one E) (hD : Γ ⊢[PRAAx] le one D)
    (hzero : Γ ⊢[PRAAx] sum c N x ≐ qzero)
    (hPrefix : Γ ⊢[PRAAx] prefixRadius c N x R E)
    (hDrops : Γ ⊢[PRAAx] monotoneDropRows (weightDifference g) v N x y one C D) :
    Γ ⊢[PRAAx] bounded (sum (productBody c g) N x)
      (R*monus (inst2 v zero y) (inst2 v N y)+N*(R*C)) (E*D) :=
  bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (zero_boundary_scaled_bound c g v N x y R E one C D hE hD hzero hPrefix hDrops)

open GaussianPositiveRadiusFiniteSum
  (boundBy rowBounds subst_boundBy subst_rowBounds row_at from_embedded_representation multiply_bound)
open GaussianRationalFiniteSum (multiplyBody multiply_body_at sum_multiply)
open GaussianRationalHorner (qmul)
open RationalCubeMidpoint (fraction fraction_represents subst_fraction)
open RationalGaussianEmbedding (embed subst_embed)

/-- The variation term in finite summation by parts is bounded by the
sum of its positive row radii times the prefix bound. This also
applies when a terminal boundary term remains. -/
theorem positive_variation_bound (c g d : PTm 2) (N x y R E : PTm n)
    (hE : Γ ⊢[PRAAx] le one E)
    (hPrefix : Γ ⊢[PRAAx] prefixRadius c N x R E)
    (hDrops : Γ ⊢[PRAAx] rowBounds (weightDifference g) d N x y) :
    Γ ⊢[PRAAx] boundBy (sum (dropBody c g) N x) (qmul (embed (fraction R E)) (sum d N y)) := by
  let r := embed (fraction R E)
  have rows : Γ ⊢[PRAAx] rowBounds (dropBody c g) (multiplyBody d) N x (pairT r y) := by
    refine .allI (.impI ?_)
    let Δ := Γ.map Fm.shift
    let sh (z : PTm n) := Syn.shift z
    let i : PTm (n+1) := var 0
    let Δi := lt i (sh N) :: Δ
    have hs : Δ ⊢[PRAAx] prefixRadius c (sh N) (sh x) (sh R) (sh E) := by
      simpa only [Δ,sh,Fm.shift,subst_prefixRadius,Syn.shift] using hPrefix.shift
    have hw : Δ ⊢[PRAAx] rowBounds (weightDifference g) d (sh N) (sh x) (sh y) := by
      simpa only [Δ,sh,Fm.shift,subst_rowBounds,Syn.shift] using hDrops.shift
    have hi : Δi ⊢[PRAAx] lt i (sh N) := Prf.hyp0
    have den : Δi ⊢[PRAAx] le one (sh E) := (Order.shift_one_le hE).wk
    have hc := prefix_at c _ _ _ _ i hs.wk hi
    have hg := row_at (weightDifference g) d _ _ _ i hw.wk hi
    have radius : sh r = embed (fraction (sh R) (sh E)) := by
      simp only [sh,r,Syn.shift,subst_embed,subst_fraction]
    have pc : Δi ⊢[PRAAx] boundBy (sum c (succ i) (sh x)) (sh r) := by
      rw [radius]
      exact from_embedded_representation _ _ _ _ den (fraction_represents _ _ den) hc
    have hb : Δi ⊢[PRAAx] boundBy (inst2 (dropBody c g) i (sh x))
        (qmul (sh r) (inst2 d i (sh y))) := by
      rw [drop_at, ← weight_at g]
      exact multiply_bound _ _ _ _ pc hg
    have out := GaussianPositiveRadiusFiniteSum.bound_congr (.eqRefl _)
      (multiply_body_at d (sh r) i (sh y)).eqSymm hb
    simpa only [Δi,Δ,sh,i,Syn.shift,subst_pairT] using out
  have hb := GaussianPositiveRadiusFiniteSum.sum_bound _ _ _ _ _ rows
  exact GaussianPositiveRadiusFiniteSum.bound_congr (.eqRefl _) (sum_multiply d r N y) hb

/-- Summation by parts with positive rational radii on individual rows.
The finite sum of those radii pays the variation on the whole interval. -/
theorem zero_boundary_positive_bound (c g d : PTm 2) (N x y R E : PTm n)
    (hE : Γ ⊢[PRAAx] le one E)
    (hzero : Γ ⊢[PRAAx] sum c N x ≐ qzero)
    (hPrefix : Γ ⊢[PRAAx] prefixRadius c N x R E)
    (hDrops : Γ ⊢[PRAAx] rowBounds (weightDifference g) d N x y) :
    Γ ⊢[PRAAx] boundBy (sum (productBody c g) N x) (qmul (embed (fraction R E)) (sum d N y)) := by
  have he := (finite_abel_eq c g x N).eqTrans
    ((qadd_congr ((qmul_congr hzero (.eqRefl _)).eqTrans (qmul_zero_left _)) (.eqRefl _)).eqTrans
      (qzero_add _ (sum_canonical _ _ _)))
  exact GaussianPositiveRadiusFiniteSum.bound_congr he.eqSymm (.eqRefl _)
    (positive_variation_bound c g d N x y R E hE hPrefix hDrops)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.GaussianAbelVariation
