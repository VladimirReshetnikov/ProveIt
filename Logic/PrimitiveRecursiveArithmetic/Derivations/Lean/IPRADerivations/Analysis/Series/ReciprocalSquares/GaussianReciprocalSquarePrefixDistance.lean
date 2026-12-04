import IPRADerivations.Analysis.Series.ReciprocalSquares.GaussianScaledReciprocalSquareInterval
import IPRADerivations.Analysis.Integration.Quadrature.GaussianRationalQuadratureDifference
import IPRADerivations.Foundations.BoundedSyntax

/-! Native reciprocal-square distance for finite prefixes, with bounds just on live rows. -/

set_option autoImplicit false
set_option maxHeartbeats 490000

namespace LeanProofs.IPRA.Analysis.GaussianReciprocalSquarePrefixDistance

open_ipra
open LeanProofs.IPRA.Foundations.BoundedSyntax (ltBit subst_ltBit lt_bit_cases lt_bit_one_iff)
open GaussianMonicResidualRadius (zero_bounded)
open GaussianRationalFiniteSum (sum sum_congr_bounded)
open GaussianRationalHorner (positive_product qzero)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalQuadratureDifference (differenceBody difference_body_at finite_sum_difference)
open GaussianRationalReciprocal (bound_congr)
open GaussianScaledReciprocalSquareInterval (rows row_at full_prefix_bound)
open RationalArithmetic (select select_one select_zero subst_select)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def liveRows (f g : PTm 2) (r C D x y : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift r) ⟶ distanceBounded
    (inst2 f (var 0) (Syn.shift x)) (inst2 g (var 0) (Syn.shift y))
    (Syn.shift C) (Syn.shift D*(succ (var 0)*succ (var 0))))

ipra_subst liveRows [Syn.shift_subst,Syn.subst_shift]

private theorem live_at (f g : PTm 2) (r C D x y i : PTm n)
    (h : Γ ⊢[PRAAx] liveRows f g r C D x y) (hi : Γ ⊢[PRAAx] lt i r) :
    Γ ⊢[PRAAx] distanceBounded (inst2 f i x) (inst2 g i y) C (D*(succ i*succ i)) := by
  have e := h.allE i
  simp only [Fm.subst_imp,subst_lt,GaussianRationalMetric.subst_distanceBounded,
    subst_inst2,PTm.subst_mul,PTm.subst_succ,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] at e
  exact e.impE hi

private def maskData (r x y : PTm n) : PTm n := pairT r (pairT x y)
private def masked (f g : PTm 2) : PTm 2 :=
  select (ltBit (var 0) (fstT (var 1))) qzero (inst2 (differenceBody f g) (var 0) (sndT (var 1)))

ipra_subst maskData

private theorem masked_at (f g : PTm 2) (r x y i : PTm n) :
    Γ ⊢[PRAAx] inst2 (masked f g) i (maskData r x y) ≐
      select (ltBit i r) qzero (inst2 (differenceBody f g) i (pairT x y)) := by
  let d := maskData r x y
  have header : Γ ⊢[PRAAx] fstT d ≐ r := fst_pair r (pairT x y)
  have payload : Γ ⊢[PRAAx] sndT d ≐ pairT x y := snd_pair r (pairT x y)
  have e : Γ ⊢[PRAAx] ltBit i (fstT d) ≐ ltBit i r := by
    ipra_congr (ltBit (var 0) (var 1) : PTm 2) with [.eqRefl i,header]
  have v := congrInst2 (differenceBody f g) (.eqRefl i) payload
  change Γ ⊢[PRAAx] Syn.subst ![i,d] (masked f g) ≐ _
  simp only [masked,subst_inst2,subst_select,subst_ltBit,subst_fstT,subst_sndT,Syn.subst_var,
    GaussianRationalHorner.subst_qzero,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (select (var 0) (var 1) (var 2) : PTm 3) with [e,.eqRefl qzero,v]

private theorem mask_live (f g : PTm 2) (r x y i : PTm n) (hi : Γ ⊢[PRAAx] lt i r) :
    Γ ⊢[PRAAx] inst2 (masked f g) i (maskData r x y) ≐ inst2 (differenceBody f g) i (pairT x y) :=
  (masked_at f g r x y i).eqTrans (select_one _ _ _ ((lt_bit_one_iff i r).iffMpr hi))

private theorem mask_dead (f g : PTm 2) (r x y i : PTm n) (hi : Γ ⊢[PRAAx] le r i) :
    Γ ⊢[PRAAx] inst2 (masked f g) i (maskData r x y) ≐ qzero := by
  have h : Γ ⊢[PRAAx] ltBit i r ≐ zero := by
    refine .orE (lt_bit_cases i r) .hyp0 ?_
    have hit : ((ltBit i r ≐ one) :: Γ) ⊢[PRAAx] lt i r :=
      (lt_bit_one_iff (Γ := Γ) i r).wk.iffMp Prf.hyp0
    exact .botE _ (lt_irrefl i _ (lt_of_lt_of_le hit hi.wk))
  exact (masked_at f g r x y i).eqTrans (select_zero _ _ _ h)

/-- Sum a reciprocal-square error on a positive finite prefix, using
only bounds on its actual rows. No conditions are imposed off the prefix. -/
theorem prefix_distance (f g : PTm 2) (r C D x y : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] liveRows f g (succ r) C D x y) :
    Γ ⊢[PRAAx] distanceBounded (sum f (succ r) x) (sum g (succ r) y) (two*C) D := by
  let R := succ r
  let s (a : PTm n) := Syn.shift a
  have eq : Γ ⊢[PRAAx] sum (masked f g) R (maskData R x y) ≐ qsub (sum f R x) (sum g R y) := by
    have fold : Γ ⊢[PRAAx] sum (masked f g) R (maskData R x y) ≐ sum (differenceBody f g) R (pairT x y) := by
      apply GaussianRationalFiniteSum.sum_congr_bounded
      refine .allI (.impI ?_)
      simpa only [s,Syn.shift,subst_maskData,subst_pairT] using
        mask_live f g (s R) (s x) (s y) (var 0) Prf.hyp0
    exact fold.eqTrans (finite_sum_difference f g R x y)
  have bounds : Γ ⊢[PRAAx] rows (masked f g) zero C D (maskData R x y) := by
    refine .allI ?_
    let i : PTm (n+1) := var 0
    let Δ := Γ.map Fm.shift
    let P := s D*(succ i*succ i)
    have hs : Δ ⊢[PRAAx] liveRows f g (s R) (s C) (s D) (s x) (s y) := by
      simpa only [Δ,s,Fm.shift,Syn.shift,subst_liveRows] using h.shift
    have hd := Order.shift_one_le hD
    have hp : Δ ⊢[PRAAx] le one P :=
      positive_product _ _ hd (positive_product _ _ (Common.one_le_succ _) (Common.one_le_succ _))
    have out : Δ ⊢[PRAAx] bounded (inst2 (masked f g) i (maskData (s R) (s x) (s y))) (s C) P := by
      refine .orE (lt_or_le i (s R)) ?_ ?_
      · have e := (mask_live (Γ := lt i (s R) :: Δ) f g (s R) (s x) (s y) i Prf.hyp0).eqTrans
          (difference_body_at f g i (s x) (s y))
        exact bound_congr e.eqSymm (.eqRefl _) (.eqRefl _)
          (live_at f g (s R) (s C) (s D) (s x) (s y) i hs.wk Prf.hyp0)
      · exact bound_congr (mask_dead f g (s R) (s x) (s y) i Prf.hyp0).eqSymm
          (.eqRefl _) (.eqRefl _) (zero_bounded (s C) P hp.wk)
    simpa only [rows,s,Δ,i,Syn.shift,subst_maskData,PTm.subst_zero] using
      bound_congr (.eqRefl _) (.eqRefl _)
        (congrMul (.eqRefl (s D)) (congrMul (congrSucc (zero_add i).eqSymm) (congrSucc (zero_add i).eqSymm))) out
  exact bound_congr eq (.eqRefl _) (.eqRefl _) (full_prefix_bound (masked f g) r C D (maskData R x y) hD bounds)

end LeanProofs.IPRA.Analysis.GaussianReciprocalSquarePrefixDistance
