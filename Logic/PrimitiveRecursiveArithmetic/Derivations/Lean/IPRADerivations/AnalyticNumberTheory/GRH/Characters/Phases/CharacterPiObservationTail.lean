import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterPiObservation

/-!
# Tails of the literal Machin arctangent sums

A bounded tail uses the same summands as the actual arctangent sampler,
starting at its earlier cutoff. The magnitude of its index `i` term
is bounded by `1 / (b * 8^p * 8^i)` when its starting index is `p`.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterPiObservationTail

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qadd)
open GaussianRationalMetric (bounded qsub)
open GaussianRationalSyntheticDivision (qadd_congr qadd_sub_cancel qsub_congr)
open CharacterPiObservation
  (arctanTerm arctanSample arctanSample_succ arctanTerm_bound subst_arctanTerm subst_arctanSample)

variable {k : ℕ} {Γ : List (Fm PTm k)}

def arctanTailBody : PTm 2 := arctanTerm (sndT (var 1)) (fstT (var 1) + var 0)

def arctanTail (b p N : PTm k) : PTm k := GaussianRationalFiniteSum.sum arctanTailBody N (pairT p b)
ipra_subst arctanTail [GaussianRationalFiniteSum.subst_sum]

theorem tail_body_at (b p i : PTm k) :
    Γ ⊢[PRAAx] inst2 arctanTailBody i (pairT p b) ≐ arctanTerm b (p+i) := by
  simp only [inst2, arctanTailBody, subst_arctanTerm, subst_fstT, subst_sndT, PTm.subst_add,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (arctanTerm (var 0) (var 1) : PTm 2)
    with [snd_pair p b, congrAdd (fst_pair p b) (.eqRefl i)] using [subst_arctanTerm]

private theorem tail_succ (b p N : PTm k) :
    Γ ⊢[PRAAx] arctanTail b p (succ N) ≐ qadd (arctanTail b p N) (arctanTerm b (p+N)) :=
  (GaussianRationalFiniteSum.sum_succ arctanTailBody N (pairT p b)).eqTrans (qadd_congr (.eqRefl _) (tail_body_at b p N))

private def prefixLaw (b p N : PTm k) : Fm PTm k :=
  arctanSample b (p+N) ≐ qadd (arctanSample b p) (arctanTail b p N)
ipra_subst prefixLaw

private theorem prefix_zero (b p : PTm k) : Γ ⊢[PRAAx] prefixLaw b p zero := by
  have h : Γ ⊢[PRAAx] arctanSample b (p+zero) ≐ arctanSample b p := by
    ipra_congr (arctanSample (var 0) (var 1) : PTm 2)
      with [.eqRefl b, add_zero p] using [subst_arctanSample]
  exact h.eqTrans
    ((qadd_congr (.eqRefl _) (GaussianRationalFiniteSum.sum_zero arctanTailBody _)).eqTrans
      (GaussianReciprocalHorner.qadd_zero_right _ (GaussianRationalFiniteSum.sum_canonical _ _ _))).eqSymm

private theorem prefix_step (b p N : PTm k) (h : Γ ⊢[PRAAx] prefixLaw b p N) :
    Γ ⊢[PRAAx] prefixLaw b p (succ N) := by
  unfold prefixLaw at h ⊢
  have he : Γ ⊢[PRAAx] arctanSample b (p+succ N) ≐ arctanSample b (succ (p+N)) := by
    ipra_congr (arctanSample (var 0) (var 1) : PTm 2)
      with [.eqRefl b, add_succ p N] using [subst_arctanSample]
  exact he.eqTrans ((arctanSample_succ b (p+N)).eqTrans
    ((qadd_congr h (.eqRefl _)).eqTrans
      ((GaussianRationalSumAlgebra.qadd_associative _ _ _).eqTrans
        (qadd_congr (.eqRefl _) (tail_succ b p N).eqSymm))))

/-- The actual sampler at `p+N` is its prefix at `p` plus the shifted tail. -/
theorem prefix_split (b p N : PTm k) :
    Γ ⊢[PRAAx] arctanSample b (p+N) ≐ qadd (arctanSample b p) (arctanTail b p N) := by
  have all : Γ ⊢[PRAAx] .all (prefixLaw (Syn.shift b) (Syn.shift p) (var 0)) := by
    ipra_qfind [subst_prefixLaw]
    · exact prefix_zero b p
    · exact prefix_step (Syn.shift b) (Syn.shift p) (var 0) Prf.hyp0
  change Γ ⊢[PRAAx] prefixLaw b p N
  ipra_simpa_inst [subst_prefixLaw] using all.allE N

theorem prefix_difference (b p N : PTm k) :
    Γ ⊢[PRAAx] qsub (arctanSample b (p+N)) (arctanSample b p) ≐ arctanTail b p N :=
  (qsub_congr (prefix_split b p N) (.eqRefl _)).eqTrans
    (qadd_sub_cancel _ _ (GaussianRationalFiniteSum.sum_canonical arctanTailBody N (pairT p b)))

theorem tail_denominator_positive (b p : PTm k) (hb : Γ ⊢[PRAAx] le (num 5) b) :
    Γ ⊢[PRAAx] le one (b*pw (num 8) p) :=
  GaussianRationalHorner.positive_product _ _
    (le_trans (le_of_eq_add (d := num 4) (by ipra_ring)) hb)
    (GaussianFactorBudget.power_positive _ _ (le_of_eq_add (d := num 7) (by ipra_ring)))

/-- Each shifted term has the exact common geometric-radius denominator. -/
theorem tail_term_bound (b p i : PTm k) (hb : Γ ⊢[PRAAx] le (num 5) b) :
    Γ ⊢[PRAAx] bounded (inst2 arctanTailBody i (pairT p b)) one
      ((b*pw (num 8) p)*pw (num 8) i) := by
  have hden : Γ ⊢[PRAAx] b*pw (num 8) (p+i) ≐ (b*pw (num 8) p)*pw (num 8) i :=
    (congrMul (.eqRefl b) (pw_add (num 8) p i)).eqTrans (mul_assoc _ _ _).eqSymm
  exact GaussianRationalReciprocal.bound_congr (tail_body_at b p i).eqSymm
    (.eqRefl _) hden (arctanTerm_bound b (p+i) hb)

/-- The same estimate under an object universal quantifier over tail indices. -/
theorem tail_decay (b p : PTm k) (hb : Γ ⊢[PRAAx] le (num 5) b) :
    Γ ⊢[PRAAx] .all (bounded (inst2 arctanTailBody (var 0) (Syn.shift (pairT p b)))
      one (Syn.shift (b*pw (num 8) p)*pw (num 8) (var 0))) := by
  refine .allI ?_
  have hb' : Γ.map Fm.shift ⊢[PRAAx] le (num 5) (Syn.shift b) := by
    simpa only [Syn.shift, PTm.subst_num] using LeanProofs.IPRA.Order.shift_le hb
  simpa only [Syn.shift, subst_pairT, PTm.subst_mul, pw, subst_ap2, PTm.subst_num] using
    tail_term_bound (Syn.shift b) (Syn.shift p) (var 0) hb'

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterPiObservationTail
