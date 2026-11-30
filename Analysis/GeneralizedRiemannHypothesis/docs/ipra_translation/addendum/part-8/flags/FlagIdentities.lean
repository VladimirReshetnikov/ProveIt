import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Core.Integers

namespace GRHPort.FlagIdentities
open_ipra exports
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
variable {n : ℕ} {Γ : List (Fm PTm n)}

abbrev signedLE (u v : ZT n) := le (u.pos+v.neg) (v.pos+u.neg)
abbrev norm2 (x y : ZT n) := x*x+y*y
abbrev det2 (a c r s : ZT n) := a*c-norm2 r s
abbrev hermitian (a c r s x y u v : ZT n) :=
  a*norm2 x y + c*norm2 u v +
  ZT.natLit 2*(x*(r*u-s*v) + y*(r*v+s*u))

/-- The exact signed identity whose two residual terms will be nonnegative. -/
theorem hermitian_identity (a c r s x y u v : ZT n) :
    Γ ⊢[PRAAx] ZT.eq (a*hermitian a c r s x y u v)
      (det2 a c r s*norm2 u v + (a*x+r*u-s*v)*(a*x+r*u-s*v)
       + (a*y+r*v+s*u)*(a*y+r*v+s*u)) := by
  dsimp only [hermitian,det2,norm2]
  ipra_lc

private theorem ordered_sq (x y : PTm n) (h : Γ ⊢[PRAAx] le x y) :
    Γ ⊢[PRAAx] le (x*y+y*x) (x*x+y*y) := by
  apply le_of_eq_add (d := monus y x * monus y x)
  refine withEq (eq_add_of_le h) fun e => ?_
  apply deriveNat; ipra_simps; rw [e]; ring

private theorem sq_nonneg (w : ZT n) :
    Γ ⊢[PRAAx] le (w*w).neg (w*w).pos := by
  rcases w with ⟨x,y⟩
  change Γ ⊢[PRAAx] le (x*y+y*x) (x*x+y*y)
  refine .orE (le_total x y) (ordered_sq _ _ Prf.hyp0) ?_
  exact le_congr (add_comm _ _) (add_comm _ _) (ordered_sq y x Prf.hyp0)

private theorem signed_slack (u v s t : ZT n)
    (h : Γ ⊢[PRAAx] ZT.eq v (u+s+t))
    (hs : Γ ⊢[PRAAx] le s.neg s.pos) (ht : Γ ⊢[PRAAx] le t.neg t.pos) :
    Γ ⊢[PRAAx] signedLE u v := by
  have hc : Γ ⊢[PRAAx] v.pos+(u.neg+s.neg+t.neg) ≐ (u.pos+s.pos+t.pos)+v.neg := h
  apply le_of_eq_add (d := monus s.pos s.neg + monus t.pos t.neg)
  ipra_lc natEq hc + natEq (eq_add_of_le hs) + natEq (eq_add_of_le ht)

/-- a*D(X,Y) >= det(G)*|Y|² as a natural-comparison object sequent.
All eight integer coordinates are arbitrary pairs of natural terms. -/
theorem hermitian_pivot (a c r s x y u v : ZT n) : Γ ⊢[PRAAx]
    signedLE (det2 a c r s*norm2 u v) (a*hermitian a c r s x y u v) := by
  exact signed_slack _ _ _ _ (hermitian_identity a c r s x y u v) (sq_nonneg _) (sq_nonneg _)

/-- The leading-coordinate cancellation at a finite 2-by-2 pivot. -/
theorem row_pivot (a b c d x y : ZT n) : Γ ⊢[PRAAx]
    ZT.eq (a*(c*x+d*y)-c*(a*x+b*y)) ((a*d-b*c)*y) := by ipra_lc

#print axioms hermitian_identity
#print axioms hermitian_pivot
#print axioms row_pivot
end GRHPort.FlagIdentities
