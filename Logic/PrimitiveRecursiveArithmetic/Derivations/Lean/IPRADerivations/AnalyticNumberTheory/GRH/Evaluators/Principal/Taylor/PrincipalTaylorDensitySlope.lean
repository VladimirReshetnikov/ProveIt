import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorCenteringReadback

/-! The literal mean slope is the sum of the two plain weighted
coefficient differences at adjacent degrees. -/

set_option autoImplicit false
set_option maxHeartbeats 140000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorDensitySlope

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianDominantPairAlgebra (radiusPoint subst_radiusPoint)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalMetric (qsub)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open GaussianRationalFiniteSum (sum multiplyBody multiply_body_at)
open PrincipalTaylorPoleTail (suffix slopeBody slope_at data subst_data)
open PrincipalTaylorCenteringReadback (plainBody plainCoefficient plainData subst_plainData plain_cutoff plain_cutoff_row)
open PrincipalTaylorPoleDefect (slope)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem first_row (H p a z j i : PTm n) :
    let A := succ (succ a)
    let m := radiusPoint (succ a) one
    Γ ⊢[PRAAx] inst2 (multiplyBody (offB plainBody)) i
      (pairT m (pairT H (plainData p A z (succ j)))) ≐
      qmul m (PrincipalTaylorPoleLinear.weightedCoefficient p A z (succ (H+i)) (succ j)) :=
  (multiply_body_at _ _ _ _).eqTrans (qmul_congr (.eqRefl _) (plain_cutoff_row H p _ z (succ j) i))

private theorem second_row (H p a z j i : PTm n) :
    let A := succ (succ a)
    Γ ⊢[PRAAx] inst2 (multiplyBody (offB plainBody)) i (pairT z (pairT H (plainData p A z j))) ≐
      qmul z (PrincipalTaylorPoleLinear.weightedCoefficient p A z (succ (H+i)) j) :=
  (multiply_body_at _ _ _ _).eqTrans (qmul_congr (.eqRefl _) (plain_cutoff_row H p _ z j i))

theorem density_slope_split (p a z H L j : PTm n) :
    let A := succ (succ a)
    let m := radiusPoint (succ a) one
    let q (N i : PTm n) := plainCoefficient N p A z i
    Γ ⊢[PRAAx] suffix p a z (succ H) L j ≐
      qadd (qmul m (qsub (q (H+L) (succ j)) (q H (succ j))))
        (qmul z (qsub (q (H+L) j) (q H j))) := by
  let A := succ (succ a)
  let m := radiusPoint (succ a) one
  let r := multiplyBody (offB plainBody)
  let X := pairT m (pairT H (plainData p A z (succ j)))
  let Y := pairT z (pairT H (plainData p A z j))
  let w := pairT X Y
  let u := data p a z (succ H) j
  let f : PTm 2 := inst2 r (var 0) (fstT (var 1))
  let g : PTm 2 := inst2 r (var 0) (sndT (var 1))
  have at₁ {k : ℕ} {Δ : List (Fm PTm k)} (i x y : PTm k) :
      Δ ⊢[PRAAx] inst2 f i (pairT x y) ≐ inst2 r i x := by
    change Δ ⊢[PRAAx] Syn.subst ![i,pairT x y] f ≐ _
    simp only [f,subst_inst2,subst_fstT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
    exact congrInst2 r (.eqRefl _) (fst_pair _ _)
  have at₂ {k : ℕ} {Δ : List (Fm PTm k)} (i x y : PTm k) :
      Δ ⊢[PRAAx] inst2 g i (pairT x y) ≐ inst2 r i y := by
    change Δ ⊢[PRAAx] Syn.subst ![i,pairT x y] g ≐ _
    simp only [g,subst_inst2,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
    exact congrInst2 r (.eqRefl _) (snd_pair _ _)
  have a₁ : Γ ⊢[PRAAx] sum f L w ≐ sum r L X := by
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    simpa only [w,Syn.shift,subst_pairT] using at₁ (var 0) (Syn.shift X) (Syn.shift Y)
  have a₂ : Γ ⊢[PRAAx] sum g L w ≐ sum r L Y := by
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    simpa only [w,Syn.shift,subst_pairT] using at₂ (var 0) (Syn.shift X) (Syn.shift Y)
  have read : Γ ⊢[PRAAx] sum slopeBody L u ≐ sum (GaussianRationalFiniteSum.addBody f g) L w := by
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    let s (x : PTm n) := Syn.shift x
    let i : PTm (n+1) := var 0
    let Δ := lt i (s L) :: Γ.map Fm.shift
    let b := succ (succ (s a))
    let x := pairT (radiusPoint (succ (s a)) one) (pairT (s H) (plainData (s p) b (s z) (succ (s j))))
    let y := pairT (s z) (pairT (s H) (plainData (s p) b (s z) (s j)))
    have index : Δ ⊢[PRAAx] succ (s H)+i ≐ succ (s H+i) := succ_add _ _
    have at_slope : Δ ⊢[PRAAx] inst2 slopeBody i (data (s p) (s a) (s z) (succ (s H)) (s j)) ≐
        slope (s p) (s a) (s z) (succ (s H+i)) (s j) := by
      refine (slope_at _ _ _ _ _ _).eqTrans ?_
      ipra_congr (slope (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5) with
        [.eqRefl _,.eqRefl _,.eqRefl _,index,.eqRefl _]
    have rg : Δ ⊢[PRAAx] inst2 (GaussianRationalFiniteSum.addBody f g) i (pairT x y) ≐
        slope (s p) (s a) (s z) (succ (s H+i)) (s j) := by
      rw [GaussianRationalFiniteSum.inst2_addBody]
      exact qadd_congr ((at₁ i x y).eqTrans (first_row (s H) (s p) (s a) (s z) (s j) i))
        ((at₂ i x y).eqTrans (second_row (s H) (s p) (s a) (s z) (s j) i))
    simpa only [Δ,s,i,u,w,X,Y,A,m,x,y,b,Syn.shift,subst_data,subst_radiusPoint,subst_pairT,subst_plainData,
      one,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using at_slope.eqTrans rg.eqSymm
  have e₁ := GaussianRationalFiniteSum.sum_multiply (Γ := Γ) (offB plainBody) m L
    (pairT H (plainData p A z (succ j)))
  have e₂ := GaussianRationalFiniteSum.sum_multiply (Γ := Γ) (offB plainBody) z L
    (pairT H (plainData p A z j))
  exact read.eqTrans ((GaussianRationalFiniteSum.sum_add f g L w).eqTrans
    (qadd_congr (a₁.eqTrans (e₁.eqTrans (qmul_congr (.eqRefl _) (plain_cutoff H L p A z (succ j)).eqSymm)))
      (a₂.eqTrans (e₂.eqTrans (qmul_congr (.eqRefl _) (plain_cutoff H L p A z j).eqSymm)))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorDensitySlope
