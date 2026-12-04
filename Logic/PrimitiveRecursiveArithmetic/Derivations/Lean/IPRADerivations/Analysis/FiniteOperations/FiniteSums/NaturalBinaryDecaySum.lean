import IPRADerivations.Core.SumOrder
import IPRADerivations.Core.Powers
import IPRADerivations.Core.CommonLemmas

/-! # A bounded finite sum with binary decay in iPRA -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.NaturalBinaryDecaySum

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem step (D S a L : PTm n)
    (h : Γ ⊢[PRAAx] le (D*S+two*L) (D*(two*L)))
    (hL : Γ ⊢[PRAAx] le (D*a) L) :
    Γ ⊢[PRAAx] le ((D*two)*(S+a)+two*L) ((D*two)*(two*L)) := by
  have pays := mul_le_mul_left two hL
  have before : Γ ⊢[PRAAx] le ((D*two)*(S+a)+two*L) (two*(D*S+two*L)) :=
    le_congr (by ipra_ring) (by ipra_ring) (add_le_add_left (two*(D*S)+two*L) pays)
  exact le_trans before (le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left two h))

/-- From `2^j a(j) ≤ L` for every included index, derive
`∑ a(j) ≤ 2L` with all comparisons in iPRA. -/
theorem sum_le_of_binary_decay (a : PTm 2) (M x L : PTm n)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift M) ⟶
      le (pw two (var 0)*inst2 a (var 0) (Syn.shift x)) (Syn.shift L))) :
    Γ ⊢[PRAAx] le (ap2 (sumF a) M x) (two*L) := by
  let A : PTm (n+1) := two*Syn.shift L
  let S : PTm (n+1) := ap2 (sumF a) (var 0) (Syn.shift x)
  let D : PTm (n+1) := pw two (var 0)
  let P : Fm PTm (n+1) := le (D*S+A) (D*A)
  have inv : Γ ⊢[PRAAx] P.subst (Syn.inst M) := by
    refine qfIndUpTo M (le_QF _ _) ?_ ?_
    · have z : Γ ⊢[PRAAx] le (pw two zero*ap2 (sumF a) zero x+two*L) (pw two zero*(two*L)) :=
        le_congr
          ((congrAdd ((congrMul (pw_zero two) (sum_zero a x)).eqTrans (mul_zero one)) (.eqRefl _)).eqTrans (zero_add _)).eqSymm
          ((congrMul (pw_zero two) (.eqRefl _)).eqTrans (one_mul _)).eqSymm (le_refl _)
      simpa only [P, A, S, D, subst_le, PTm.subst_add, PTm.subst_mul, pw, subst_ap2, Syn.subst_var,
        Syn.inst_zero, Syn.subst_inst_shift, two, one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using z
    · simp only [P, A, S, D, subst_le, PTm.subst_add, PTm.subst_mul, pw, subst_ap2, Syn.subst_var,
        Syn.repl_zero, subst_repl_shift, two, one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
      refine .impI ?_
      let Δ := lt (var 0) (Syn.shift M) :: P :: Γ.map Fm.shift
      have range : Δ ⊢[PRAAx] lt (var 0) (Syn.shift M) := Prf.hyp0
      have paid := h.allOpen.wk.wk.impE range
      have arithmetic := step (pw two (var 0)) (ap2 (sumF a) (var 0) (Syn.shift x))
        (inst2 a (var 0) (Syn.shift x)) (Syn.shift L) Prf.hyp1 paid
      exact le_congr
        (congrAdd (congrMul (pw_succ two (var 0)).eqSymm (sum_succ' a (var 0) (Syn.shift x)).eqSymm) (.eqRefl _))
        (congrMul (pw_succ two (var 0)).eqSymm (.eqRefl _)) arithmetic
  have bound : Γ ⊢[PRAAx] le (pw two M*ap2 (sumF a) M x+two*L) (pw two M*(two*L)) := by
    simpa only [P, A, S, D, subst_le, PTm.subst_add, PTm.subst_mul, pw, subst_ap2, Syn.subst_var,
      Syn.inst_zero, Syn.subst_inst_shift, two, one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using inv
  exact Common.mul_cancel_le (pw_one_le Common.one_le_two M) (le_trans (le_add_right _ _) bound)

end LeanProofs.IPRA.Analysis.NaturalBinaryDecaySum
