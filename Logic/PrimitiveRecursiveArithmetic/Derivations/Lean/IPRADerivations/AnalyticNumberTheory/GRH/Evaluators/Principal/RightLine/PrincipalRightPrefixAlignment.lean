import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalRawPrefixRetiming
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterRightStripTail

/-! Original principal right-strip prefixes compared at a common cutoff and sampling clock. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightPrefixAlignment

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexQuarticVariation (weightedPhase)
open CorrectedCharacterScheduledTail (body_at tableData subst_tableData)
open CorrectedCharacterWeightedTail (body)
open GaussianCoefficientNameBounds (bounded_radius_mono_one unit unit_positive)
open GaussianDominantPairAlgebra (radius_bounded)
open GaussianRationalDistanceOrder (distance_symmetric)
open GaussianRationalFiniteProduct (offset_at)
open GaussianRationalFiniteSum (sum sum_canonical sum_index_congr)
open GaussianRationalHorner (positive_product qadd qmul)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalReciprocal (bound_congr bounded_product_one_left)
open GaussianRationalSyntheticDivision (qadd_sub_cancel qmul_congr qsub_congr)
open GaussianScaledReciprocalSquareInterval (rows tail_bound)
open PrincipalRawPrefixRetiming (prefix_later)
open PrincipalTaylorCommonHead (unitSample unitTable unit_table_at subst_unitTable)
open PrincipalTaylorCommonRowError (rawHead)
open RawCharacterRightStripTail (weighted_phase_square_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem prefix_at_cutoff (X N q K p a b tpos tneg den : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le one N) (hNX : Γ ⊢[PRAAx] le N X)
    (hp : Γ ⊢[PRAAx] le (num 7) p) (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] le (two*b) a) (hden : Γ ⊢[PRAAx] le one den) :
    Γ ⊢[PRAAx] distanceBounded (rawHead X q K p a b tpos tneg den)
      (rawHead N q K p a b tpos tneg den) (num 65) (num 64*N) := by
  let x := tableData (unitTable q) q K p a b tpos tneg den
  let Y := monus X N
  let F := offB body
  let y := pairT N x
  let u := sum F Y y
  have h64 : Γ ⊢[PRAAx] le one (num 64) := Common.one_le_succ (num 63)
  have square : Γ ⊢[PRAAx] rows F N (num 65) (num 64) y := by
    refine .allI ?_
    let s (v : PTm n) := Syn.shift v
    let Δ := Γ.map Fm.shift
    let i : PTm (n+1) := var 0
    let j := s N+i
    let d := succ j
    let x' := tableData (unitTable (s q)) (s q) (s K) (s p) (s a) (s b) (s tpos) (s tneg) (s den)
    have hp' : Δ ⊢[PRAAx] le (num 7) (s p) := by
      simpa only [s,Δ,Syn.shift,Fm.shift,subst_le,PTm.subst_num] using hp.shift
    have ha' : Δ ⊢[PRAAx] le (two*s b) (s a) := by
      simpa only [s,Δ,Syn.shift,Fm.shift,subst_le,PTm.subst_mul,two,PTm.subst_succ,PTm.subst_zero] using ha.shift
    have hd := Common.one_le_succ (Γ := Δ) j
    have phase := weighted_phase_square_bound (s K) (s p) d (s a) (s b) (s tpos) (s tneg) (s den)
      hp' hd (Order.shift_one_le hb) ha' (Order.shift_one_le hden)
    have unitRow : Δ ⊢[PRAAx] bounded (unitSample (s q) d) one one :=
      bounded_radius_mono_one (Common.eqb_le_one _ _) (radius_bounded _ _ (le_refl one))
    have row := bounded_product_one_left (positive_product _ _ (pw_one_le hd two) (Common.one_le_succ (num 63)))
      unitRow phase
    have read : Δ ⊢[PRAAx] inst2 F i (pairT (s N) x') ≐
        qmul (unitSample (s q) d) (weightedPhase (s K) (s p) (s a) (s b) (s tpos) (s tneg) (s den) d) :=
      (offset_at body (s N) i x').eqTrans ((body_at (unitTable (s q)) (s q) (s K) (s p)
        (s a) (s b) (s tpos) (s tneg) (s den) j).eqTrans
        (qmul_congr (unit_table_at (s q) d (Common.pos_of_one_le (Order.shift_one_le hq))) (.eqRefl _)))
    have denom : Δ ⊢[PRAAx] pw d two*num 64 ≐ num 64*(d*d) :=
      (mul_comm _ _).eqTrans (congrMul (.eqRefl _) (Common.pw_two d))
    simpa only [rows,y,x,x',s,Δ,i,j,d,Syn.shift,subst_pairT,subst_tableData,subst_unitTable,PTm.subst_num] using
      bound_congr read.eqSymm (one_mul _) denom row
  have split : Γ ⊢[PRAAx] rawHead X q K p a b tpos tneg den ≐ qadd (rawHead N q K p a b tpos tneg den) u :=
    (sum_index_congr body (eq_add_of_le hNX) (.eqRefl x)).eqTrans (GaussianRationalMatrixFiniteSums.sum_split body N Y x)
  have read : Γ ⊢[PRAAx] qsub (rawHead X q K p a b tpos tneg den) (rawHead N q K p a b tpos tneg den) ≐ u :=
    (qsub_congr split (.eqRefl _)).eqTrans (qadd_sub_cancel _ u (sum_canonical F Y y))
  exact bound_congr read.eqSymm (.eqRefl _) (.eqRefl _) (tail_bound F N Y (num 65) (num 64) y hN h64 square)

/-- Truncate the original principal sample and retime the retained prefix, with both explicit original error scales. -/
theorem prefix_at_later_clock (X N q K K' p p' a b tpos tneg den : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le one N) (hNX : Γ ⊢[PRAAx] le N X)
    (hp : Γ ⊢[PRAAx] le (num 7) p) (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] le (two*b) a) (hden : Γ ⊢[PRAAx] le one den)
    (hpK : Γ ⊢[PRAAx] le p K) (hK : Γ ⊢[PRAAx] le K K') (hpp : Γ ⊢[PRAAx] le p p') :
    Γ ⊢[PRAAx] distanceBounded (rawHead X q K p a b tpos tneg den)
      (rawHead N q K' p' a b tpos tneg den)
      (num 65*unit p+(N*num 4)*(num 64*N)) ((num 64*N)*unit p) := by
  have hA := positive_product _ _ (Common.one_le_succ (num 63)) hN
  have hB := unit_positive (Γ := Γ) p
  exact GaussianReconstructionRoots.distance_triangle _ _ _ _ _ _ _ hA hB
    (prefix_at_cutoff X N q K p a b tpos tneg den hq hN hNX hp hb ha hden)
    (distance_symmetric _ _ _ _ hB
      (prefix_later N q K K' p p' a b tpos tneg den (Common.pos_of_one_le hq) hb hden hpK hK hpp))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightPrefixAlignment
