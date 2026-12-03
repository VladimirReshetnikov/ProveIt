import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalBlockSums
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.GaussianRationalProductAlgebra

/-! Products of actual kept and rejected occurrences, using the
original bounded selector and the Gaussian multiplication fold. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalFilteredProduct

open_ipra
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank rank_zero rank_succ sel_rank)
open LeanProofs.IPRA.Foundations.FiniteGluing (sg_of_ne)
open LeanProofs.IPRA.Foundations.BoundedFormulas (sg_of_zero)
open GaussianRationalBlockSums (selectedBody filteredData selected_body_at)
open GaussianRationalFiniteProduct (qprod product_index_congr product_zero product_succ product_canonical product_congr_bounded)
open GaussianRationalFiniteSum (termsEqual)
open GaussianRationalHorner (qmul canonical)
open GaussianRationalSyntheticDivision (qone subst_qone qmul_congr)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalProductAlgebra (multiplyBody multiply_body_at product_multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def maskBody (K f : PTm 2) : PTm 2 :=
  RationalArithmetic.select (LeanProofs.IPRA.Signum.sg (inst2 K (var 0) (fstT (var 1)))) qone (inst2 f (var 0) (sndT (var 1)))

def selectedPrefix (K f : PTm 2) (P p x u : PTm n) : PTm n :=
  qprod (selectedBody K f) (rank K u p) (filteredData P p x)

def maskedPrefix (K f : PTm 2) (p x u : PTm n) : PTm n := qprod (maskBody K f) u (pairT p x)

ipra_subst selectedPrefix [rank]
ipra_subst maskedPrefix

@[simp] theorem mask_entry (K f : PTm 2) (i y : PTm n) :
    inst2 (maskBody K f) i y = RationalArithmetic.select (LeanProofs.IPRA.Signum.sg (inst2 K i (fstT y))) qone (inst2 f i (sndT y)) := by
  have ks : Syn.subst ![i,y] (inst2 K (var 0) (fstT (var 1))) = inst2 K i (fstT y) := by
    simp only [inst2,Syn.subst_subst]
    congr 1
    funext j
    fin_cases j <;> simp
  have fs : Syn.subst ![i,y] (inst2 f (var 0) (sndT (var 1))) = inst2 f i (sndT y) := by
    simp only [inst2,Syn.subst_subst]
    congr 1
    funext j
    fin_cases j <;> simp
  change Syn.subst ![i,y] (RationalArithmetic.select (LeanProofs.IPRA.Signum.sg (inst2 K (var 0) (fstT (var 1)))) qone
    (inst2 f (var 0) (sndT (var 1)))) = _
  simp only [RationalArithmetic.subst_select,LeanProofs.IPRA.Signum.sg,PTm.subst_monus,
    ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero,subst_qone,ks,fs]

theorem mask_body_at (K f : PTm 2) (p x i : PTm n) : Γ ⊢[PRAAx]
    inst2 (maskBody K f) i (pairT p x) ≐ RationalArithmetic.select (LeanProofs.IPRA.Signum.sg (inst2 K i p)) qone (inst2 f i x) := by
  rw [mask_entry]
  exact GaussianRationalMonicReconstruction.select_congr
    (Common.congrSg (congrInst2 K (.eqRefl _) (fst_pair _ _))) (.eqRefl _)
    (congrInst2 f (.eqRefl _) (snd_pair _ _))

private theorem mask_zero (K f : PTm 2) (p x i : PTm n) (h : Γ ⊢[PRAAx] inst2 K i p ≐ zero) :
    Γ ⊢[PRAAx] inst2 (maskBody K f) i (pairT p x) ≐ qone :=
  (mask_body_at _ _ _ _ _).eqTrans (RationalArithmetic.select_zero _ _ _ (sg_of_zero h))

private theorem mask_kept (K f : PTm 2) (p x i : PTm n) (h : Γ ⊢[PRAAx] neg (inst2 K i p ≐ zero)) :
    Γ ⊢[PRAAx] inst2 (maskBody K f) i (pairT p x) ≐ inst2 f i x :=
  (mask_body_at _ _ _ _ _).eqTrans (RationalArithmetic.select_one _ _ _ (sg_of_ne h))

private theorem filter_zero (K f : PTm 2) (P p x : PTm n) : Γ ⊢[PRAAx]
    selectedPrefix K f P p x zero ≐ maskedPrefix K f p x zero :=
  (product_index_congr _ (rank_zero _ _) (.eqRefl _)).eqTrans ((product_zero _ _).eqTrans (product_zero _ _).eqSymm)

private theorem filter_step (K f : PTm 2) (P p x u : PTm n) (hu : Γ ⊢[PRAAx] lt u P)
    (ih : Γ ⊢[PRAAx] selectedPrefix K f P p x u ≐ maskedPrefix K f p x u) :
    Γ ⊢[PRAAx] selectedPrefix K f P p x (succ u) ≐ maskedPrefix K f p x (succ u) := by
  refine .orE (eq_or_ne (inst2 K u p) zero) ?_ ?_
  · have r : (inst2 K u p ≐ zero) :: Γ ⊢[PRAAx] rank K (succ u) p ≐ rank K u p :=
      (rank_succ _ _ _).eqTrans ((congrAdd (.eqRefl _) (sg_of_zero Prf.hyp0)).eqTrans (add_zero _))
    exact (product_index_congr _ r (.eqRefl _)).eqTrans
      (ih.wk.eqTrans ((product_succ _ _ _).eqTrans
        ((qmul_congr (.eqRefl _) (mask_zero _ _ _ _ _ Prf.hyp0)).eqTrans
          (qmul_one_right _ (product_canonical _ _ _)))).eqSymm)
  · have r : neg (inst2 K u p ≐ zero) :: Γ ⊢[PRAAx] rank K (succ u) p ≐ succ (rank K u p) :=
      (rank_succ _ _ _).eqTrans ((congrAdd (.eqRefl _) (sg_of_ne Prf.hyp0)).eqTrans (succ_eq_add_one _).eqSymm)
    exact (product_index_congr _ r (.eqRefl _)).eqTrans
      ((product_succ _ _ _).eqTrans
        ((qmul_congr ih.wk ((selected_body_at _ _ _ _ _ _).eqTrans
          (congrInst2 f (sel_rank K hu.wk Prf.hyp0) (.eqRefl _)))).eqTrans
            ((product_succ _ _ _).eqTrans
              (qmul_congr (.eqRefl _) (mask_kept _ _ _ _ _ Prf.hyp0))).eqSymm))

theorem filter_prefix (K f : PTm 2) (P p x u : PTm n) (hu : Γ ⊢[PRAAx] le u P) : Γ ⊢[PRAAx]
    selectedPrefix K f P p x u ≐ maskedPrefix K f p x u := by
  let invariant := selectedPrefix K f (Syn.shift P) (Syn.shift p) (Syn.shift x) (var 0) ≐
    maskedPrefix K f (Syn.shift p) (Syn.shift x) (var 0)
  suffices result : Γ ⊢[PRAAx] invariant.subst (Syn.inst u) by simpa [invariant] using result
  refine qfIndAtMost hu trivial ?_ ?_
  · simpa [invariant] using filter_zero (Γ := Γ) K f P p x
  · simp [invariant]
    exact .impI (filter_step _ _ _ _ _ _ Prf.hyp0 Prf.hyp1)

def complement (K : PTm 2) : PTm 2 := eqb K zero

theorem complement_entry (K : PTm 2) (i p : PTm n) :
    inst2 (complement K) i p = eqb (inst2 K i p) zero := by
  simp only [complement,inst2,subst_eqb,ConciseIPRA.PTm.subst_zero]

private theorem mask_partition (K f : PTm 2) (p x i : PTm n)
    (hc : Γ ⊢[PRAAx] canonical (inst2 f i x)) : Γ ⊢[PRAAx]
    inst2 f i x ≐ inst2 (multiplyBody (maskBody K f) (maskBody (complement K) f)) i (pairT p x) := by
  rw [multiply_body_at]
  refine (eq_or_ne (inst2 K i p) zero).orE ?_ ?_
  · let Δ := (inst2 K i p ≐ zero) :: Γ
    have hit : Δ ⊢[PRAAx] neg (inst2 (complement K) i p ≐ zero) := by
      rw [complement_entry]
      have hz : Δ ⊢[PRAAx] inst2 K i p ≐ zero := Prf.hyp0
      exact .impI (succ_ne_zero' _ ((eqb_of_eq hz).wk.eqSymm.eqTrans Prf.hyp0))
    exact ((qmul_congr (mask_zero K f p x i Prf.hyp0) (mask_kept _ f p x i hit)).eqTrans
      ((qmul_commutative _ _).eqTrans (qmul_one_right _ hc.wk))).eqSymm
  · let Δ := neg (inst2 K i p ≐ zero) :: Γ
    have miss : Δ ⊢[PRAAx] inst2 (complement K) i p ≐ zero := by
      rw [complement_entry]
      exact eqb_of_ne Prf.hyp0
    exact ((qmul_congr (mask_kept K f p x i Prf.hyp0) (mask_zero _ f p x i miss)).eqTrans
      (qmul_one_right _ hc.wk)).eqSymm

/-- The products over the actual two complementary selections
partition the entire original occurrence product. -/
theorem partition_product (K f : PTm 2) (P p x : PTm n)
    (hc : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift P) ⟶ canonical (inst2 f (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] qprod f P x ≐ qmul (selectedPrefix K f P p x P) (selectedPrefix (complement K) f P p x P) := by
  have rows : Γ ⊢[PRAAx] termsEqual f (multiplyBody (maskBody K f) (maskBody (complement K) f))
      P x (pairT p x) := by
    refine .allI (.impI ?_)
    let sh (u : PTm n) := Syn.shift u
    let i : PTm (n+1) := var 0
    let Δ := lt i (sh P) :: Γ.map Fm.shift
    have hcan : Δ ⊢[PRAAx] canonical (inst2 f i (sh x)) := hc.allOpen.wk.impE Prf.hyp0
    simpa only [Δ,sh,Syn.shift,subst_pairT] using mask_partition K f (sh p) (sh x) i hcan
  exact (product_congr_bounded _ _ _ _ _ rows).eqTrans
    ((product_multiply _ _ _ _).eqTrans
      (qmul_congr (filter_prefix K f P p x P (le_refl _)).eqSymm
        (filter_prefix (complement K) f P p x P (le_refl _)).eqSymm))

end LeanProofs.IPRA.Analysis.GaussianRationalFilteredProduct
