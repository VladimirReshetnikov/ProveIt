import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueAlgebra
import IPRADerivations.Foundations.GuardedTotalization

/-!
# The residue product with a single changed factor

The folded state is the unit before the distinguished factor and its
value afterwards. All three step equations use the same finite residue
multiplication table.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueUnitFold

open_ipra exports
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)
open HeckeColengthResidueAlgebra
  (productVector subst_productVector productFold subst_productFold product_fold_zero product_fold_succ)

set_option autoImplicit false
set_option maxHeartbeats 760000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def prefixValue (U A p j : PTm k) : PTm k := sel (sg (monus j p)) A U

ipra_subst prefixValue [sel, sg, subst_ap1, subst_ap2]

private theorem prefix_on (U A p j : PTm k) (h : Γ ⊢[PRAAx] lt p j) :
    Γ ⊢[PRAAx] prefixValue U A p j ≐ A :=
  sel_one ((Common.congrSg (Common.monus_succ_of_lt h)).eqTrans (sg_succ _))

private theorem prefix_off (U A p j : PTm k) (h : Γ ⊢[PRAAx] le j p) :
    Γ ⊢[PRAAx] prefixValue U A p j ≐ U :=
  sel_zero ((Common.congrSg h).eqTrans sg_zero)

private theorem product_vector_congr (q T D : PTm k) {A A' B B' : PTm k}
    (ha : Γ ⊢[PRAAx] A ≐ A') (hb : Γ ⊢[PRAAx] B ≐ B') :
    Γ ⊢[PRAAx] productVector q T D A B ≐ productVector q T D A' B' := by
  ipra_congr (productVector (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [.eqRefl q, .eqRefl T, .eqRefl D, ha, hb]

private theorem prefix_step (q T D U A p j : PTm k)
    (hUU : Γ ⊢[PRAAx] productVector q T D U U ≐ U)
    (hUA : Γ ⊢[PRAAx] productVector q T D U A ≐ A)
    (hAU : Γ ⊢[PRAAx] productVector q T D A U ≐ A) :
    Γ ⊢[PRAAx] productVector q T D (prefixValue U A p j) (sel (eqb j p) A U) ≐
      prefixValue U A p (succ j) := by
  refine .orE (lt_or_le p j) ?_ ?_
  · exact (product_vector_congr q T D (prefix_on U A p j Prf.hyp0)
      (sel_zero (eqb_zero_of_gt Prf.hyp0))).eqTrans
        (hAU.wk.eqTrans (prefix_on U A p (succ j)
          (lt_of_lt_of_le Prf.hyp0 (le_succ_self j))).eqSymm)
  · refine .orE (lt_or_eq_of_le Prf.hyp0) ?_ ?_
    · exact (product_vector_congr q T D (prefix_off U A p j (le_of_lt Prf.hyp0))
        (sel_zero (eqb_zero_of_lt Prf.hyp0))).eqTrans
          (hUU.wk.wk.eqTrans (prefix_off U A p (succ j) Prf.hyp0).eqSymm)
    · let Δ := (j ≐ p) :: le j p :: Γ
      have below : Δ ⊢[PRAAx] le j p := Prf.hyp0.wk
      have above : Δ ⊢[PRAAx] lt p (succ j) :=
        lt_congr Prf.hyp0 (.eqRefl (succ j)) (le_refl (succ j))
      exact (product_vector_congr q T D (prefix_off U A p j below)
        (sel_one (eqb_of_eq Prf.hyp0))).eqTrans
          (hUA.wk.wk.eqTrans (prefix_on U A p (succ j) above).eqSymm)

/-- The actual finite residue fold reads the distinguished factor
when all other factors are the same unit. -/
theorem product_fold_single_factor (body : PTm 2) (q T D U A N p x : PTm k)
    (hp : Γ ⊢[PRAAx] lt p N)
    (hFactors : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 body (var 0) (Syn.shift x) ≐
        sel (eqb (var 0) (Syn.shift p)) (Syn.shift A) (Syn.shift U)))
    (hUU : Γ ⊢[PRAAx] productVector q T D U U ≐ U)
    (hUA : Γ ⊢[PRAAx] productVector q T D U A ≐ A)
    (hAU : Γ ⊢[PRAAx] productVector q T D A U ≐ A) :
    Γ ⊢[PRAAx] productFold body q T D U N x ≐ A := by
  let q' := Syn.shift q
  let T' := Syn.shift T
  let D' := Syn.shift D
  let U' := Syn.shift U
  let A' := Syn.shift A
  let p' := Syn.shift p
  let x' := Syn.shift x
  let I : Fm PTm (k + 1) := productFold body q' T' D' U' (var 0) x' ≐ prefixValue U' A' p' (var 0)
  have atN : Γ ⊢[PRAAx] I.subst (Syn.inst N) := by
    refine qfIndUpTo N trivial ?_ ?_
    · have base := (product_fold_zero (Γ := Γ) body q T D U x).eqTrans
        (prefix_off U A p zero (zero_le p)).eqSymm
      simpa only [I, q', T', D', U', A', p', x', Fm.subst_eq, subst_productFold, subst_prefixValue,
        Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using base
    · refine .impI ?_
      let Δ := lt (var 0) (Syn.shift N) :: I :: Γ.map Fm.shift
      have eq : Δ ⊢[PRAAx] inst2 body (var 0) x' ≐ sel (eqb (var 0) p') A' U' :=
        hFactors.allOpen.wk.wk.impE Prf.hyp0
      have hUU' : Δ ⊢[PRAAx] productVector q' T' D' U' U' ≐ U' := by
        simpa only [Δ, q', T', D', U', Fm.shift, Fm.subst_eq, subst_productVector, Syn.shift] using hUU.shift.wk.wk
      have hUA' : Δ ⊢[PRAAx] productVector q' T' D' U' A' ≐ A' := by
        simpa only [Δ, q', T', D', U', A', Fm.shift, Fm.subst_eq, subst_productVector, Syn.shift] using hUA.shift.wk.wk
      have hAU' : Δ ⊢[PRAAx] productVector q' T' D' A' U' ≐ A' := by
        simpa only [Δ, q', T', D', U', A', Fm.shift, Fm.subst_eq, subst_productVector, Syn.shift] using hAU.shift.wk.wk
      have step := (product_fold_succ (Γ := Δ) body q' T' D' U' (var 0) x').eqTrans
        ((product_vector_congr q' T' D' Prf.hyp0.wk eq).eqTrans
          (prefix_step q' T' D' U' A' p' (var 0) hUU' hUA' hAU'))
      simpa only [Δ, I, q', T', D', U', A', p', x', Fm.subst_eq, subst_productFold, subst_prefixValue,
        subst_repl_shift, Syn.subst_var, Syn.repl_zero] using step
  have result : Γ ⊢[PRAAx] productFold body q T D U N x ≐ prefixValue U A p N := by
    simpa only [I, q', T', D', U', A', p', x', Fm.subst_eq, subst_productFold, subst_prefixValue,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using atN
  exact result.eqTrans (prefix_on U A p N hp)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueUnitFold
