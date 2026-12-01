import IPRADerivations.Core.CommonLemmas

namespace GRHPort.SturmSigns
open_ipra exports
variable {n : Nat} {Γ : List (Fm PTm n)}

/-- The identity at a zero of the middle polynomial in a signed remainder chain.
Both neighboring evaluations are stored as differences of natural numbers. -/
abbrev balance (d e p m r s : PTm n) := d*p + e*r ≐ d*m + e*s

theorem opposite {d e p m r s : PTm n} (pos : Γ ⊢[PRAAx] le one d)
    (h : Γ ⊢[PRAAx] balance d e p m r s) (hp : Γ ⊢[PRAAx] lt m p) :
    Γ ⊢[PRAAx] lt r s := by
  refine .orE (lt_or_le r s) Prf.hyp0 ?_
  have a : (le s r :: Γ) ⊢[PRAAx] lt (d*m) (d*p) :=
    le_trans (le_congr (by ipra_ring) (by ipra_ring) (add_le_add_left (d*m) pos.wk))
      (mul_le_mul_left d hp.wk)
  have b := mul_le_mul_left e (Prf.hyp0 : (le s r :: Γ) ⊢[PRAAx] le s r)
  have c : (le s r :: Γ) ⊢[PRAAx] lt (d*m+e*s) (d*p+e*r) :=
    le_congr (succ_add _ _) (.eqRefl _) (Common.add_le_add a b)
  exact lt_irrefl _ _ (lt_congr (.eqRefl _) h.wk c)

abbrev signs (d e p m r s : PTm n) : Fm PTm n :=
    le one d ⟶ le one e ⟶ balance d e p m r s ⟶
    (((lt m p ⟶ lt r s) ⋏ (lt r s ⟶ lt m p)) ⋏
     ((lt p m ⟶ lt s r) ⋏ (lt s r ⟶ lt p m)))

theorem signs_rule (d e p m r s : PTm n) : Γ ⊢[PRAAx] signs d e p m r s := by
  refine .impI (.impI (.impI ?_))
  let Δ := balance d e p m r s :: le one e :: le one d :: Γ
  have a : Δ ⊢[PRAAx] balance d e p m r s := Prf.hyp0
  have b : Δ ⊢[PRAAx] balance e d s r m p :=
    (add_comm _ _).eqTrans (a.eqSymm.eqTrans (add_comm _ _))
  have hd : Δ ⊢[PRAAx] le one d := Prf.hyp1.wk
  have he : Δ ⊢[PRAAx] le one e := Prf.hyp1
  exact .andI (.andI (.impI (opposite hd.wk a.wk Prf.hyp0))
                    (.impI (opposite he.wk b.wk Prf.hyp0)))
              (.andI (.impI (opposite hd.wk a.eqSymm.wk Prf.hyp0))
                    (.impI (opposite he.wk b.eqSymm.wk Prf.hyp0)))

abbrev matrix : Fm PTm 6 := signs (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)

theorem signs_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 6 matrix :=
  closeUniv 6 (signs_rule _ _ _ _ _ _)

end GRHPort.SturmSigns
#print axioms GRHPort.SturmSigns.signs_closed
