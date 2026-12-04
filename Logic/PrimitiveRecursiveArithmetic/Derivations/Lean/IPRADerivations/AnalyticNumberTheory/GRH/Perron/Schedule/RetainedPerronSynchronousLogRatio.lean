import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Kernel.RetainedPerronHarmonicLogOrder
import IPRADerivations.Analysis.Names.Rates.GaussianNamedDiagonalRate
import IPRADerivations.Analysis.Names.Differences.GaussianNamedDifference
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianScalarDifferenceEmbedding
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalGaussianRealPart

/-! A normalized log ratio whose two original harmonic logs use the same clock. -/

set_option autoImplicit false
set_option maxHeartbeats 420000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronSynchronousLogRatio

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianCoefficientNormOrder (qsub_self)
open GaussianEuclideanDistanceName (pointCN)
open GaussianExponentialReference (recode_fixed)
open GaussianFastValueCut (exponent regular regular_at name_at name_fast)
open GaussianGammaFiniteApproximantName (logF log_regular)
open GaussianNameRingLaws (normalized_to_sample)
open GaussianNamedDiagonalRate (diagonalRate cross_of_diagonal_rate)
open GaussianNamedDifference (name_regular sample_error)
open GaussianNameEquivalence (point_at crossEquivalent)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same distance_symmetric)
open GaussianRationalHorner (canonical positive_product)
open GaussianRationalMetric (distanceBounded qsub qsub_canonical)
open GaussianRationalSyntheticBounds (natCode add_monotone)
open GaussianRationalSyntheticDivision (qsub_congr)
open GaussianScalarDifferenceEmbedding (endpoint_difference)
open GaussianSignedNameExponentialOrder (real_sample_at)
open RationalArgmin (rationalLE rationalLE_congr transitive reflexive eq_le)
open RationalGaussianEmbedding (axis axis_congr embed_axis)
open RationalGaussianRealPart (real_zero)
open RetainedPerronHarmonicLogOrder (log_real_samples log_sample_order_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def rawF : PR 2 :=
  PTm.toPR (qsub (ap2 logF (var 0) (fstT (var 1))) (ap2 logF (var 0) (sndT (var 1))) : PTm 2)

def coefficientF : PR 2 := GaussianFastValueCut.nameF rawF
def coefficientData (B N : PTm n) : PTm n := GaussianFastValueCut.nameData two (pairT B N)
ipra_subst coefficientData

private theorem raw_at (p B N : PTm n) :
    Γ ⊢[PRAAx] ap2 rawF p (pairT B N) ≐ qsub (ap2 logF p B) (ap2 logF p N) := by
  have read : Γ ⊢[PRAAx] ap2 rawF p (pairT B N) ≐
      qsub (ap2 logF p (fstT (pairT B N))) (ap2 logF p (sndT (pairT B N))) := by
    change Γ ⊢[PRAAx] PTm.app rawF ![p,pairT B N] ≐ _
    simpa only [rawF,GaussianRationalMetric.subst_qsub,subst_ap2,subst_fstT,subst_sndT,Syn.subst_var,
      Matrix.cons_val_zero,Matrix.cons_val_one] using toPR_eq (Γ := Γ)
      (qsub (ap2 logF (var 0) (fstT (var 1))) (ap2 logF (var 0) (sndT (var 1))) : PTm 2) ![p,pairT B N]
  exact read.eqTrans (qsub_congr (congrAp2 logF (.eqRefl p) (fst_pair B N))
    (congrAp2 logF (.eqRefl p) (snd_pair B N)))

private theorem raw_regular (B N : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] regular rawF two (pairT B N) := by
  refine .allI (.allI ?_)
  let Δ := (Γ.map Fm.shift).map Fm.shift
  let sh (u : PTm n) := Syn.shift (Syn.shift u)
  let p : PTm (n+2) := var 1
  let q : PTm (n+2) := var 0
  have hb : Δ ⊢[PRAAx] le one (sh B) := Order.shift_one_le (Order.shift_one_le hB)
  have hn : Δ ⊢[PRAAx] le one (sh N) := Order.shift_one_le (Order.shift_one_le hN)
  have b := point_at logF (sh B) p q (log_regular (sh B) hb)
  have c := point_at logF (sh N) p q (log_regular (sh N) hn)
  have e := GaussianNamedDifference.difference_distance _ _ _ _ _ _ _
    (positive_product _ _ (unit_positive p) (unit_positive q)) b c
  have radius : Δ ⊢[PRAAx] (unit p+unit q)+(unit p+unit q) ≐ two*(unit p+unit q) := by ipra_ring
  simpa only [Δ,regular,sh,p,q,Syn.shift,subst_pairT,two,one,PTm.subst_succ,PTm.subst_zero] using
    distance_congr (raw_at p (sh B) (sh N)).eqSymm (raw_at q (sh B) (sh N)).eqSymm radius (.eqRefl _) e

theorem coefficient_regular (B N : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] pointCN coefficientF (coefficientData B N) :=
  name_fast _ _ _ (raw_regular B N hB hN)

/-- The actual normalized difference subtracts two canonical original
log samples observed at a single, common later clock. -/
theorem coefficient_at (p B N : PTm n) :
    Γ ⊢[PRAAx] ap2 coefficientF p (coefficientData B N) ≐
      qsub (ap2 logF (exponent two p) B) (ap2 logF (exponent two p) N) := by
  let t := exponent (n := n) two p
  let y := qsub (ap2 logF t B) (ap2 logF t N)
  exact (name_at rawF two (pairT B N) p).eqTrans
    ((GaussianNameArithmetic.recode_congr (raw_at t B N)).eqTrans
      (recode_fixed y (qsub_canonical _ _)))

/-- The same synchronized program represents the original difference of
the two regular logarithm names used in the product identity. -/
theorem coefficient_cross (B N : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] crossEquivalent coefficientF (GaussianNamedDifference.nameF logF logF)
      (coefficientData B N) (GaussianNamedDifference.data B N) := by
  apply cross_of_diagonal_rate _ _ _ _ (num 9) (coefficient_regular B N hB hN)
    (name_regular logF logF B N (log_regular B hB) (log_regular N hN))
  refine .allI ?_
  let Δ := Γ.map Fm.shift
  let b := Syn.shift B
  let v := Syn.shift N
  let p : PTm (n+1) := var 0
  have hb : Δ ⊢[PRAAx] le one b := Order.shift_one_le hB
  have hv : Δ ⊢[PRAAx] le one v := Order.shift_one_le hN
  have left := distance_congr (.eqRefl _) (raw_at p b v) (.eqRefl _) (.eqRefl _)
    (normalized_to_sample rawF two (pairT b v) p (raw_regular b v hb hv))
  have right := distance_symmetric _ _ _ _ (unit_positive p)
    (sample_error logF logF b v p (log_regular b hb) (log_regular v hv))
  have cost : Δ ⊢[PRAAx] (two+one)+num 6 ≐ num 9 := by ipra_ring
  have error : Δ ⊢[PRAAx] distanceBounded (ap2 coefficientF p (coefficientData b v))
      (ap2 (GaussianNamedDifference.nameF logF logF) p (GaussianNamedDifference.data b v)) (num 9) (unit p) := by
    change Δ ⊢[PRAAx] distanceBounded
      (ap2 (GaussianFastValueCut.nameF rawF) p (GaussianFastValueCut.nameData two (pairT b v)))
      (ap2 (GaussianNamedDifference.nameF logF logF) p (GaussianNamedDifference.data b v)) (num 9) (unit p)
    exact distance_congr (.eqRefl _) (.eqRefl _) cost (.eqRefl _)
      (distance_triangle_same _ _ _ _ _ _ (unit_positive p) left right)
  simpa only [Δ,b,v,p,diagonalRate,Syn.shift,subst_coefficientData,GaussianNamedDifference.subst_data,
    PTm.subst_num,PTm.subst_add,PTm.subst_succ,PTm.subst_zero] using error

private theorem order_after_difference (a b c : PTm n)
    (ha : Γ ⊢[PRAAx] canonical a ⋏ axis a) (hb : Γ ⊢[PRAAx] canonical b ⋏ axis b)
    (hc : Γ ⊢[PRAAx] canonical c ⋏ axis c)
    (h : Γ ⊢[PRAAx] rationalLE (fstT a) (fstT b)) :
    Γ ⊢[PRAAx] rationalLE (fstT (qsub a c)) (fstT (qsub b c)) := by
  let z := RationalArithmetic.negative (fstT c)
  let A := RationalArithmetic.add (fstT a) z
  let B := RationalArithmetic.add (fstT b) z
  have order := add_monotone (fstT a) (fstT b) z z h (reflexive z)
  have left : Γ ⊢[PRAAx] fstT (qsub a c) ≐ RationalArithmetic.recode A :=
    (congrFst (endpoint_difference a c ha hc)).eqSymm.eqTrans (fst_pair _ _)
  have right : Γ ⊢[PRAAx] fstT (qsub b c) ≐ RationalArithmetic.recode B :=
    (congrFst (endpoint_difference b c hb hc)).eqSymm.eqTrans (fst_pair _ _)
  exact rationalLE_congr left.eqSymm right.eqSymm
    (transitive (eq_le (RationalArithmetic.recode_equal A))
      (transitive order (eq_le (RationalArithmetic.recode_equal B).eqSymm)))

/-- The coefficient has the expected sign with the two harmonic
logarithms observed at their identical normalized clock. -/
theorem coefficient_sign_at (p B N : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (hN : Γ ⊢[PRAAx] le one N) :
    ((Γ ⊢[PRAAx] le N B) →
      (Γ ⊢[PRAAx] rationalLE (natCode zero) (fstT (ap2 coefficientF p (coefficientData B N))))) ∧
    ((Γ ⊢[PRAAx] le B N) →
      (Γ ⊢[PRAAx] rationalLE (fstT (ap2 coefficientF p (coefficientData B N))) (natCode zero))) := by
  let t := exponent (n := n) two p
  let a := ap2 logF t B
  let b := ap2 logF t N
  let out := ap2 coefficientF p (coefficientData B N)
  have ha : Γ ⊢[PRAAx] canonical a ⋏ axis a := real_sample_at logF B t (log_real_samples B)
  have hb : Γ ⊢[PRAAx] canonical b ⋏ axis b := real_sample_at logF N t (log_real_samples N)
  have bz : Γ ⊢[PRAAx] fstT (qsub b b) ≐ natCode zero := (congrFst (qsub_self b)).eqTrans real_zero
  have rd : Γ ⊢[PRAAx] fstT out ≐ fstT (qsub a b) := congrFst (coefficient_at p B N)
  constructor
  · intro order
    exact rationalLE_congr bz rd.eqSymm
      (order_after_difference b a b hb ha hb (log_sample_order_at t N B hN order))
  · intro order
    exact rationalLE_congr rd.eqSymm bz
      (order_after_difference a b b ha hb hb (log_sample_order_at t B N hB order))

theorem coefficient_axis_at (p B N : PTm n) :
    Γ ⊢[PRAAx] canonical (ap2 coefficientF p (coefficientData B N)) ⋏
      axis (ap2 coefficientF p (coefficientData B N)) := by
  let t := exponent (n := n) two p
  let a := ap2 logF t B
  let b := ap2 logF t N
  have e := coefficient_at (Γ := Γ) p B N
  have repr := endpoint_difference (Γ := Γ) a b (real_sample_at logF B t (log_real_samples B))
    (real_sample_at logF N t (log_real_samples N))
  exact .andI (GaussianRationalHorner.canonical_congr e (qsub_canonical a b))
    (axis_congr (repr.eqTrans e.eqSymm) (embed_axis _))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronSynchronousLogRatio
