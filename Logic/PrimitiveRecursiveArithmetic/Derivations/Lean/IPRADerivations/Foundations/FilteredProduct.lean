import IPRADerivations.Foundations.FilteredEnumerationCode
import IPRADerivations.Core.ProdLemmas

/-!
# Products over an actual bounded filtered enumeration

Multiplying over the retained labels agrees with scanning the original
interval and assigning a factor of one to each skipped label. The proof
uses prefix ranks and the checked selector.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.FilteredProduct

open_ipra
open LeanProofs.ConciseIPRA.PTm (zero succ)
open LeanProofs.IPRA.Signum (sg sg_zero)
open FiniteGluing (sg_of_ne)
open FilteredEnumeration (rank rank_zero rank_succ sel sel_spec sel_rank)
open FilteredEnumerationCode (subst_sel sel_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def selectedBody (K F : PTm 2) : PTm 2 :=
  inst2 F (sel K (var 0) (fstT (var 1)) (fstT (sndT (var 1)))) (sndT (sndT (var 1)))

private def maskedBody (K F : PTm 2) : PTm 2 :=
  sg (inst2 K (var 0) (fstT (var 1)))*inst2 F (var 0) (sndT (var 1)) +
    monus one (sg (inst2 K (var 0) (fstT (var 1))))

def selectedProduct (K F : PTm 2) (P p x : PTm n) : PTm n :=
  ap2 (prodF (selectedBody K F)) (rank K P p) (pairT P (pairT p x))

def maskedProduct (K F : PTm 2) (P p x : PTm n) : PTm n := ap2 (prodF (maskedBody K F)) P (pairT p x)

ipra_subst selectedProduct [rank, subst_ap2, subst_pairT]
ipra_subst maskedProduct [subst_ap2, subst_pairT]

-- The extra parameter of the factor body is independent of the filter.
theorem selected_body_at (K F : PTm 2) (r P p x : PTm n) :
    Γ ⊢[PRAAx] inst2 (selectedBody K F) r (pairT P (pairT p x)) ≐ inst2 F (sel K r P p) x := by
  let z := pairT P (pairT p x)
  have h := snd_pair (Γ := Γ) P (pairT p x)
  have ep := (congrFst h).eqTrans (fst_pair p x)
  have ex := (congrSnd h).eqTrans (snd_pair p x)
  have index := sel_congr (Γ := Γ) K (.eqRefl r) (fst_pair P (pairT p x)) ep
  have args : (fun i => Syn.subst ![r,z]
      (![sel K (var 0) (fstT (var 1)) (fstT (sndT (var 1))),sndT (sndT (var 1))] i)) =
      ![sel K r (fstT z) (fstT (sndT z)),sndT (sndT z)] := by
    funext i
    have vals : i.val = 0 ∨ i.val = 1 := by omega
    have cases : i = 0 ∨ i = 1 := vals.imp Fin.ext Fin.ext
    rcases cases with hi | hi <;> subst i <;> simp only [subst_sel, subst_fstT, subst_sndT,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  dsimp only [z] at args
  simpa only [selectedBody, inst2, Syn.subst_subst, args] using congrInst2 F index ex

private theorem masked_body_at (K F : PTm 2) (i p x : PTm n) :
    inst2 (maskedBody K F) i (pairT p x) =
      sg (inst2 K i (fstT (pairT p x)))*inst2 F i (sndT (pairT p x)) +
        monus one (sg (inst2 K i (fstT (pairT p x)))) := by
  let z := pairT p x
  have fp : (fun j => Syn.subst ![i,z] ((![var 0,fstT (var 1)] : Fin 2 → PTm 2) j)) = ![i,fstT z] := by
    funext j
    fin_cases j
    · rfl
    · change Syn.subst ![i,z] (fstT (var 1)) = fstT z
      simp only [subst_fstT, Syn.subst_var, Matrix.cons_val_one]; rfl
  have sp : (fun j => Syn.subst ![i,z] ((![var 0,sndT (var 1)] : Fin 2 → PTm 2) j)) = ![i,sndT z] := by
    funext j
    fin_cases j
    · rfl
    · change Syn.subst ![i,z] (sndT (var 1)) = sndT z
      simp only [subst_sndT, Syn.subst_var, Matrix.cons_val_one]; rfl
  dsimp only [z] at fp sp
  simp only [maskedBody, inst2, sg, PTm.subst_add, PTm.subst_mul, LeanProofs.IPRA.PTm.subst_monus,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_subst, fp, sp]

private theorem masked_factor_at (K F : PTm 2) (i p x : PTm n) :
    Γ ⊢[PRAAx] inst2 (maskedBody K F) i (pairT p x) ≐
      sg (inst2 K i p)*inst2 F i x + monus one (sg (inst2 K i p)) := by
  rw [masked_body_at]
  have e := Common.congrSg (congrInst2 K (.eqRefl i) (fst_pair (Γ := Γ) p x))
  exact congrAdd (congrMul e (congrInst2 F (.eqRefl i) (snd_pair p x))) (congrMonus (.eqRefl _) e)

private theorem sel_extend (K : PTm 2) {r P Q p : PTm n}
    (hr : Γ ⊢[PRAAx] lt r (rank K P p)) (hpq : Γ ⊢[PRAAx] le P Q) :
    Γ ⊢[PRAAx] sel K r Q p ≐ sel K r P p := by
  let x := sel K r P p
  have h := sel_spec K hr
  have eq : Γ ⊢[PRAAx] rank K x p ≐ r := h.andE₂.andE₂
  exact (sel_congr K eq.eqSymm (.eqRefl Q) (.eqRefl p)).eqTrans
    (sel_rank K (lt_of_lt_of_le h.andE₁ hpq) h.andE₂.andE₁)

private theorem product_prefix (K F : PTm 2) (P p x : PTm n) :
    Γ ⊢[PRAAx] ap2 (prodF (selectedBody K F)) (rank K P p) (pairT (succ P) (pairT p x)) ≐
      selectedProduct K F P p x := by
  apply prod_congr_bounded
  simp only [Syn.shift, subst_ap2, subst_pairT, ConciseIPRA.PTm.subst_succ]
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (rank K (Syn.shift P) (Syn.shift p)) :: Γ.map Fm.shift
  have eq := sel_extend (Γ := Δ) K (r := var 0) (p := Syn.shift p)
    Prf.hyp0 (le_succ_self (Syn.shift P))
  exact (selected_body_at K F (var 0) (succ (Syn.shift P)) (Syn.shift p) (Syn.shift x)).eqTrans
    ((congrInst2 F eq (.eqRefl _)).eqTrans (selected_body_at K F _ _ _ _).eqSymm)

private theorem selected_zero (K F : PTm 2) (p x : PTm n) :
    Γ ⊢[PRAAx] selectedProduct K F zero p x ≐ one :=
  (congrAp2 (prodF (selectedBody K F)) (rank_zero K p) (.eqRefl _)).eqTrans (prod_zero _ _)

private theorem selected_succ (K F : PTm 2) (P p x : PTm n) :
    Γ ⊢[PRAAx] selectedProduct K F (succ P) p x ≐ selectedProduct K F P p x * inst2 (maskedBody K F) P (pairT p x) := by
  let Z : Fm PTm n := inst2 K P p ≐ zero
  refine .orE (zero_or_succ (inst2 K P p)) ?_ ?_
  · let Δ := Z :: Γ
    have z : Δ ⊢[PRAAx] sg (inst2 K P p) ≐ zero := (Common.congrSg Prf.hyp0).eqTrans sg_zero
    have bound := (rank_succ (Γ := Δ) K P p).eqTrans ((congrAdd (.eqRefl _) z).eqTrans (add_zero _))
    have mask : Δ ⊢[PRAAx] inst2 (maskedBody K F) P (pairT p x) ≐ one := by
      refine (masked_factor_at _ _ _ _ _).eqTrans ?_
      exact (congrAdd (congrMul z (.eqRefl _)) (congrMonus (.eqRefl _) z)).eqTrans
        ((congrAdd (zero_mul _) (monus_zero _)).eqTrans (zero_add _))
    exact (congrAp2 (prodF (selectedBody K F)) bound (.eqRefl _)).eqTrans
      ((product_prefix K F P p x).eqTrans
        ((congrMul (.eqRefl _) mask).eqTrans (Common.mul_one_right _)).eqSymm)
  · let Δ := (inst2 K P p ≐ succ (pred (inst2 K P p))) :: Γ
    have hk : Δ ⊢[PRAAx] neg (inst2 K P p ≐ zero) :=
      .impI (succ_ne_zero' Fm.bot (Prf.hyp1.eqSymm.eqTrans Prf.hyp0))
    have sign := sg_of_ne hk
    have bound := (rank_succ (Γ := Δ) K P p).eqTrans
      ((congrAdd (.eqRefl _) sign).eqTrans (succ_eq_add_one _).eqSymm)
    have mask : Δ ⊢[PRAAx] inst2 (maskedBody K F) P (pairT p x) ≐ inst2 F P x := by
      refine (masked_factor_at _ _ _ _ _).eqTrans ?_
      exact (congrAdd (congrMul sign (.eqRefl _)) (congrMonus (.eqRefl _) sign)).eqTrans
        ((congrAdd (one_mul _) (monus_self _)).eqTrans (add_zero _))
    have head := (selected_body_at (Γ := Δ) K F (rank K P p) (succ P) p x).eqTrans
      ((congrInst2 F (sel_rank K (le_refl (succ P)) hk) (.eqRefl _)).eqTrans mask.eqSymm)
    exact (congrAp2 (prodF (selectedBody K F)) bound (.eqRefl _)).eqTrans
      ((prod_succ _ _ _).eqTrans (congrMul (product_prefix K F P p x) head))

/-- Filling each rejected slot with one gives the same product as using
the actual selected labels in order. -/
theorem selected_product_eq_masked (K F : PTm 2) (P p x : PTm n) :
    Γ ⊢[PRAAx] selectedProduct K F P p x ≐ maskedProduct K F P p x := by
  let I : Fm PTm (n+1) :=
    selectedProduct K F (var 0) (Syn.shift p) (Syn.shift x) ≐ maskedProduct K F (var 0) (Syn.shift p) (Syn.shift x)
  suffices h : Γ ⊢[PRAAx] I.subst (Syn.inst P) by
    simpa only [I, Fm.subst_eq, subst_selectedProduct, subst_maskedProduct,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using h
  refine qfIndUpTo P (P := I) trivial ?_ ?_
  · simpa only [I, Fm.subst_eq, subst_selectedProduct, subst_maskedProduct,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, maskedProduct, subst_ap2, subst_pairT] using
        (selected_zero K F p x).eqTrans (prod_zero (maskedBody K F) (pairT p x)).eqSymm
  · simp only [I, Fm.subst_eq, subst_selectedProduct, subst_maskedProduct,
      Syn.subst_var, Syn.repl_zero, subst_repl_shift]
    refine .impI ((selected_succ K F _ _ _).eqTrans ?_)
    exact ((congrMul Prf.hyp1 (.eqRefl _)).eqTrans (prod_succ _ _ _).eqSymm)

end LeanProofs.IPRA.Foundations.FilteredProduct
