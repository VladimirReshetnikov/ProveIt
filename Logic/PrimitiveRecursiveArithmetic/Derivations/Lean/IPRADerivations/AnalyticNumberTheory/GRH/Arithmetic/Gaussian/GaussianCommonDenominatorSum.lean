import IPRADerivations.Analysis.Euler.Integration.Incomplete.IntegerValues.GaussianEulerIncompleteFactorialDenominator
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalFiniteSum

/-! For a shared positive denominator, Gaussian addition of scaled
nonnegative numerators is the exact integer fold on those numerators. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.GaussianCommonDenominatorSum

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator subst_radiusPoint radius_congr radius_represents)
open GaussianEulerIncompleteFactorialDenominator (radius_add_same)
open GaussianRationalHorner (qzero canonical_unique ofGaussian_canonical zero_represents)
open GaussianRationalSyntheticDivision (qzero_canonical qadd_congr)
open GaussianRationalFiniteSum (sum subst_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def radiusData (a F x : PTm n) : PTm n := pairT a (pairT F x)

ipra_subst radiusData [subst_pairT]

def radiusBody (f : PTm 2) : PTm 2 :=
  let x := var 1
  radiusPoint (fstT x*inst2 f (var 0) (sndT (sndT x))) (fstT (sndT x))

theorem radius_body_at (f : PTm 2) (a F x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (radiusBody f) i (radiusData a F x) ≐ radiusPoint (a*inst2 f i x) F := by
  let y := radiusData a F x
  have r : Γ ⊢[PRAAx] sndT y ≐ pairT F x := snd_pair _ _
  have l : Γ ⊢[PRAAx] fstT y ≐ a := fst_pair _ _
  simp only [radiusBody,inst2,subst_radiusPoint,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,PTm.subst_mul,Syn.subst_subst]
  have e : Syn.subst (fun j => Syn.subst ![i,y] (![var 0,sndT (sndT (var 1))] j)) f =
      inst2 f i (sndT (sndT y)) := by
    unfold inst2
    congr 1
    funext j
    fin_cases j <;> simp
  rw [e]
  exact radius_congr (congrMul l (congrInst2 f (.eqRefl i) ((congrSnd r).eqTrans (snd_pair _ _))))
    ((congrFst r).eqTrans (fst_pair _ _))

private theorem zero_radius (F : PTm n) (hF : Γ ⊢[PRAAx] le one F) : Γ ⊢[PRAAx] radiusPoint zero F ≐ qzero :=
  canonical_unique _ _ (radiusNumerator zero) F (ofGaussian_canonical _ _ hF) qzero_canonical hF
    (radius_represents zero F hF) (zero_represents F)

private def sumLaw (f : PTm 2) (a F x N : PTm n) : Fm PTm n :=
  sum (radiusBody f) N (radiusData a F x) ≐ radiusPoint (a*ap2 (sumF f) N x) F

ipra_subst sumLaw [subst_sum,subst_radiusData,subst_radiusPoint,subst_ap2]

/-- Exact conversion of a complete Gaussian sum into its supplied
scaled natural numerator. -/
theorem radius_sum (f : PTm 2) (a F x N : PTm n) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] sum (radiusBody f) N (radiusData a F x) ≐ radiusPoint (a*ap2 (sumF f) N x) F := by
  let a' := Syn.shift a
  let F' := Syn.shift F
  let x' := Syn.shift x
  have all : Γ ⊢[PRAAx] .all (sumLaw f a' F' x' (var 0)) := by
    ipra_qfind [subst_sumLaw]
    · have out : Γ ⊢[PRAAx] sumLaw f a F x zero :=
        (GaussianRationalFiniteSum.sum_zero _ _).eqTrans
          ((radius_congr ((congrMul (.eqRefl a) (LeanProofs.IPRA.sum_zero f x)).eqTrans (mul_zero a)) (.eqRefl F)).eqTrans
            (zero_radius F hF)).eqSymm
      simpa only [a',F',x',Syn.subst_inst_shift] using out
    · let i : PTm (n+1) := var 0
      let Δ := sumLaw f a' F' x' i :: Γ.map Fm.shift
      have IH : Δ ⊢[PRAAx] sumLaw f a' F' x' i := Prf.hyp0
      have pos : Δ ⊢[PRAAx] le one F' := (LeanProofs.IPRA.Order.shift_one_le hF).wk
      have tail : Δ ⊢[PRAAx] a'*ap2 (sumF f) i x'+a'*inst2 f i x' ≐ a'*ap2 (sumF f) (succ i) x' :=
        (mul_add a' _ _).eqSymm.eqTrans (congrMul (.eqRefl a') (LeanProofs.IPRA.sum_succ f i x').eqSymm)
      have out : Δ ⊢[PRAAx] sumLaw f a' F' x' (succ i) :=
        (GaussianRationalFiniteSum.sum_succ _ _ _).eqTrans
          ((qadd_congr IH (radius_body_at f a' F' x' i)).eqTrans
            ((radius_add_same _ _ _ pos).eqTrans (radius_congr tail (.eqRefl F'))))
      simpa only [a',F',x',i,subst_repl_shift] using out
  have out : Γ ⊢[PRAAx] sumLaw f a F x N := by
    simpa only [a',F',x',subst_sumLaw,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using all.allE N
  exact out

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.GaussianCommonDenominatorSum
