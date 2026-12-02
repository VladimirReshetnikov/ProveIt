import IPRADerivations.AnalyticNumberTheory.PowerResidueRows
import IPRADerivations.DiophantineNumberTheory.PrimitiveReduction

/-!
# The forward transfer for progression rows (`riemann_ipra_prime_criteria_2026-11-20`, `thm:powerdivisor`)

Packet: `analytic-number-theory/riemann_ipra_prime_criteria_2026-11-20`, `new-growth.tex`, proof of Theorem
`thm:powerdivisor`: "The forward formula now uses `A_{q,b_d}` at its `d`th term and skips the nonunits … In both
directions the input bound applies to the index chosen at each term because its constant precedes all residue choices …
use `t_d = 0` at an excluded residue."

* `subst_InA`: substitution commutes with the input-bound formula `PowerDivisorGrowth.InA`;
* `InR`: the input bound uniform over the reduced residues `b' < q`:
  `∀b' (b' < q → gcd(b', q) = 1 → ∀M |A_{q,b'}(M)|^{4r} ≤ c M^{2r+1})`;
* `forward_res_core`: for `q ≥ 2`, reduced `b < q`, `h ≥ 2`, `r ≥ 1`, `InR` gives
  `|B_{h;q,b}(N)|^{2r} ≤ (c+1)(8r)^{2r} N^{r+1}`: by `PowerResidueRows.masked_B` the row is the twisted sum, its `d`th
  term is `[gcd(d^h, q) = 1] A_{q,b_{d^h}}(⌊N/d^h⌋)` (`PowerResidueRows.tw_A`), which is `0` at a nonunit and is bounded
  by `InR` at the reduced residue `b_{d^h}` (`PowerResidue.res_lt`, `PowerResidue.res_cop`) otherwise; then
  `PowerTransfer.transfer`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.PowerResidueForward

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.PowerTwistPrefix (tBt tbtB tbtB_at)
open LeanProofs.IPRA.AnalyticNumberTheory.PowerResidueRows
open LeanProofs.IPRA.AnalyticNumberTheory.PowerDivisorGrowth (InA mqB mq_at arg_bound allE_shift subst_cons_shift)
open LeanProofs.IPRA.AnalyticNumberTheory.PowerDivisorInversion (Zp)
open LeanProofs.IPRA.AnalyticNumberTheory.PowerTransfer (transfer TermBound k4 r8)
open LeanProofs.IPRA.AnalyticNumberTheory.PNTStageStep (pos_of_one_le)
open LeanProofs.IPRA.DiophantineNumberTheory.PrimitiveReduction (pw_zero_base)
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (congrPw)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedBound (absd_congr)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A bound for the unit branch bounds the power of the difference after masking. -/
theorem gated_power_bound {u X Y K R : PTm n} (hK : Γ ⊢[PRAAx] le one K) (hu : Γ ⊢[PRAAx] (u ≐ zero) ⋎ (u ≐ one))
    (h : ((u ≐ one) :: Γ) ⊢[PRAAx] le (pw (absd X Y) K) R) :
    Γ ⊢[PRAAx] le (pw (absd (u * X) (u * Y)) K) R := by
  refine .orE hu ?_ ?_
  · have z : ((u ≐ zero) :: Γ) ⊢[PRAAx] u ≐ zero := Prf.hyp0
    have a := (absd_congr (mul_eq_zero_of_left (b := X) z) (mul_eq_zero_of_left (b := Y) z)).eqTrans
      ((congrAdd (monus_self zero) (monus_self zero)).eqTrans (zero_add _))
    exact le_congr ((congrPw a (.eqRefl _)).eqTrans (pw_zero_base (pos_of_one_le hK.wk))).eqSymm
      (.eqRefl _) (zero_le _)
  · have eq (t : PTm n) := (congrMul (Prf.hyp0 : ((u ≐ one) :: Γ) ⊢[PRAAx] u ≐ one) (.eqRefl t)).eqTrans (one_mul t)
    exact le_congr (congrPw (absd_congr (eq X) (eq Y)) (.eqRefl _)).eqSymm (.eqRefl _) h

variable (aP aN : PTm 2)

theorem subst_InA {m : ℕ} (σ : Fin n → PTm m) (x r c : PTm n) :
    (InA aP aN x r c).subst σ = InA aP aN (Syn.subst σ x) (Syn.subst σ r) (Syn.subst σ c) := by
  simp [InA, Fm.subst_all, subst_le, subst_ap2, subst_up_shift_pal, Syn.up_zero]

/-- The input bound at every reduced residue `b' < q`. -/
abbrev InR (q y r c : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift q) ⟶ (gcd (var 0) (Syn.shift q) ≐ one) ⟶
    InA (mask aP) (mask aN) (pairT (pairT (Syn.shift q) (var 0)) (Syn.shift y)) (Syn.shift r) (Syn.shift c))

/-- `InR` at a residue term `t` of the shifted context. -/
theorem inR_at {q y r c : PTm n} (hA : Γ ⊢[PRAAx] InR aP aN q y r c) (t : PTm (n + 1)) :
    (Γ.map Fm.shift) ⊢[PRAAx] lt t (Syn.shift q) ⟶ (gcd t (Syn.shift q) ≐ one) ⟶
      InA (mask aP) (mask aN) (pairT (pairT (Syn.shift q) t) (Syn.shift y)) (Syn.shift r) (Syn.shift c) := by
  have b := allE_shift hA t
  simp only [Fm.subst_imp, lt, subst_le, Fm.subst_eq, subst_ex2, subst_InA, subst_pairT, Syn.subst_var,
    Fin.cases_zero, subst_cons_shift, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] at b
  exact b

/-- Evaluate the residue-uniform input at the inverse residue, with nonunits masked out. -/
theorem gated_inR_at {q b y r c : PTm n} (hq : Γ ⊢[PRAAx] le two q) (hb : Γ ⊢[PRAAx] lt b q)
    (hc : Γ ⊢[PRAAx] gcd b q ≐ one) (hr : Γ ⊢[PRAAx] le one r)
    (H : Γ ⊢[PRAAx] InR aP aN q y r c) (D M : PTm (n + 1)) :
    let bD := res D (Syn.shift q) (Syn.shift b)
    let x := pairT (pairT (Syn.shift q) bD) (Syn.shift y)
    let u := eqb (gcd D (Syn.shift q)) one
    Γ.map Fm.shift ⊢[PRAAx] le (pw (absd (u * Apre (mask aP) M x) (u * Apre (mask aN) M x)) (k4 (Syn.shift r)))
      (Syn.shift c * pw M (succ (two * Syn.shift r))) := by
  obtain ⟨hq', _, hc'⟩ := hyps_shift hq hb hc
  have hk : Γ.map Fm.shift ⊢[PRAAx] le one (k4 (Syn.shift r)) := by
    ipra_le sl (Order.shift_one_le hr) + 3 * 𝔞 (Syn.shift r)
  dsimp only
  refine gated_power_bound hk (eqb_cases _ _) ?_
  let C : List (Fm PTm (n + 1)) := (eqb (gcd D (Syn.shift q)) one ≐ one) :: Γ.map Fm.shift
  have hu : C ⊢[PRAAx] gcd D (Syn.shift q) ≐ one := eq_of_eqb Prf.hyp0
  have i := inR_at aP aN H (res D (Syn.shift q) (Syn.shift b))
  have h := Prf.allE M (.impE (.impE i.wk (res_lt hq'.wk)) (res_cop hq'.wk hu hc'.wk))
  simp only [subst_le, subst_ap2, PTm.subst_add, PTm.subst_monus, PTm.subst_mul, ConciseIPRA.PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at h
  exact h

/-- `|B_{h;q,b}(N)|^{2r} ≤ (c+1)(8r)^{2r} N^{r+1}` from the residue-uniform bound `|A_{q,b'}(M)|^{4r} ≤ c M^{2r+1}`. -/
theorem forward_res_core {q b h r c : PTm n} (hq : Γ ⊢[PRAAx] le two q) (hb : Γ ⊢[PRAAx] lt b q)
    (hc : Γ ⊢[PRAAx] gcd b q ≐ one) (hh : Γ ⊢[PRAAx] le two h) (hr : Γ ⊢[PRAAx] le one r) (y : PTm n)
    (hA : Γ ⊢[PRAAx] InR aP aN q y r c) (N : PTm n) :
    Γ ⊢[PRAAx] le (pw (absd (MB aP N q b h y) (MB aN N q b h y)) (two * r))
      (succ c * pw (r8 r) (two * r) * pw N (succ r)) := by
  have hh1 : Γ ⊢[PRAAx] le one h := by ipra_le sl hh + 1
  have ht : Γ ⊢[PRAAx] TermBound (tbtB (tw aP)) (tbtB (tw aN)) mqB N (Zp N h (Xp q b h y)) r c := by
    refine .allI (.impI ?_)
    rw [show Syn.shift (Zp N h (Xp q b h y)) =
      Zp (Syn.shift N) (Syn.shift h) (Xp (Syn.shift q) (Syn.shift b) (Syn.shift h) (Syn.shift y)) by simp [Syn.shift]]
    let Λ : List (Fm PTm (n + 1)) := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
    let Z := Xp (Syn.shift q) (Syn.shift b) (Syn.shift h) (Syn.shift y)
    let D := pw (succ (var 0)) (Syn.shift h)
    let M := quo (Syn.shift N) D
    let xD := pairT (pairT (Syn.shift q) (res D (Syn.shift q) (Syn.shift b))) (Syn.shift y)
    let u := eqb (gcd D (Syn.shift q)) one
    have term (a : PTm 2) : Λ ⊢[PRAAx] inst2 (tbtB (tw a)) (var 0) (Zp (Syn.shift N) (Syn.shift h) Z) ≐
        u * Apre (mask a) M xD :=
      (tbtB_at (tw a) _ _ _ _).eqTrans (tw_A a _ _ _ _ _ _)
    have em := mq_at (Γ := Λ) (var 0) (Syn.shift N) (Syn.shift h) Z
    exact le_congr (congrPw (absd_congr (term aP) (term aN)) (.eqRefl _)).eqSymm
      (congrMul (.eqRefl _) (congrPw em (.eqRefl _))).eqSymm ((gated_inR_at aP aN hq hb hc hr hA D M).wk)
  have tr := transfer (tbtB (tw aP)) (tbtB (tw aN)) mqB hr (arg_bound hh N (Xp q b h y)) ht
  have s1 := masked_B aP hq hb hc hh1 N y
  have s2 := masked_B aN hq hb hc hh1 N y
  exact le_congr (congrPw (absd_congr s1 s2) (.eqRefl _)).eqSymm (.eqRefl _) tr

end LeanProofs.IPRA.AnalyticNumberTheory.PowerResidueForward
