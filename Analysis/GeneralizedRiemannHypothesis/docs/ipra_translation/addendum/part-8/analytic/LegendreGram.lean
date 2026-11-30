import IPRADerivations.Core.CommonLemmas
namespace GRHPort.LegendreGram
open_ipra exports
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Exact Gram decomposition with signed input coordinates encoded by pairs. -/
theorem gram_3 (u0 u1 u2 v0 v1 v2 : PTm n) : Γ ⊢[PRAAx]
    ((num 3)*((u0*u0 + v0*v0) + (u1*u1 + v1*v1) + (u2*u2 + v2*v2)) + (two*(u0 + u1 + u2)*(v0 + v1 + v2)) + ((two*(v1 + u2)*(u1 + v2)) + (two*(u0 + v2)*(v0 + u2)) + (two*(v0 + u1)*(u0 + v1)))) ≐
    ((num 3)*((two*u0*v0) + (two*u1*v1) + (two*u2*v2)) + ((u0 + u1 + u2)*(u0 + u1 + u2) + (v0 + v1 + v2)*(v0 + v1 + v2)) + (((v1 + u2)*(v1 + u2) + (u1 + v2)*(u1 + v2)) + ((u0 + v2)*(u0 + v2) + (v0 + u2)*(v0 + u2)) + ((v0 + u1)*(v0 + u1) + (u0 + v1)*(u0 + v1)))) := by
  ipra_ring

#print axioms gram_3

/-- Exact Gram decomposition with signed input coordinates encoded by pairs. -/
theorem gram_5 (u0 u1 u2 u3 u4 v0 v1 v2 v3 v4 : PTm n) : Γ ⊢[PRAAx]
    ((num 5)*((u0*u0 + v0*v0) + (u1*u1 + v1*v1) + (u2*u2 + v2*v2) + (u3*u3 + v3*v3) + (u4*u4 + v4*v4)) + (two*(u0 + u1 + u2 + u3 + u4)*(v0 + v1 + v2 + v3 + v4)) + ((two*(u1 + v2 + v3 + u4)*(v1 + u2 + u3 + v4)) + (two*(u0 + u2 + v3 + v4)*(v0 + v2 + u3 + u4)) + (two*(v0 + u1 + u3 + v4)*(u0 + v1 + v3 + u4)) + (two*(v0 + v1 + u2 + u4)*(u0 + u1 + v2 + v4)) + (two*(u0 + v1 + v2 + u3)*(v0 + u1 + u2 + v3)))) ≐
    ((num 5)*((two*u0*v0) + (two*u1*v1) + (two*u2*v2) + (two*u3*v3) + (two*u4*v4)) + ((u0 + u1 + u2 + u3 + u4)*(u0 + u1 + u2 + u3 + u4) + (v0 + v1 + v2 + v3 + v4)*(v0 + v1 + v2 + v3 + v4)) + (((u1 + v2 + v3 + u4)*(u1 + v2 + v3 + u4) + (v1 + u2 + u3 + v4)*(v1 + u2 + u3 + v4)) + ((u0 + u2 + v3 + v4)*(u0 + u2 + v3 + v4) + (v0 + v2 + u3 + u4)*(v0 + v2 + u3 + u4)) + ((v0 + u1 + u3 + v4)*(v0 + u1 + u3 + v4) + (u0 + v1 + v3 + u4)*(u0 + v1 + v3 + u4)) + ((v0 + v1 + u2 + u4)*(v0 + v1 + u2 + u4) + (u0 + u1 + v2 + v4)*(u0 + u1 + v2 + v4)) + ((u0 + v1 + v2 + u3)*(u0 + v1 + v2 + u3) + (v0 + u1 + u2 + v3)*(v0 + u1 + u2 + v3)))) := by
  ipra_ring

#print axioms gram_5

/-- Exact Gram decomposition with signed input coordinates encoded by pairs. -/
theorem gram_7 (u0 u1 u2 u3 u4 u5 u6 v0 v1 v2 v3 v4 v5 v6 : PTm n) : Γ ⊢[PRAAx]
    ((num 7)*((u0*u0 + v0*v0) + (u1*u1 + v1*v1) + (u2*u2 + v2*v2) + (u3*u3 + v3*v3) + (u4*u4 + v4*v4) + (u5*u5 + v5*v5) + (u6*u6 + v6*v6)) + (two*(u0 + u1 + u2 + u3 + u4 + u5 + u6)*(v0 + v1 + v2 + v3 + v4 + v5 + v6)) + ((two*(v1 + v2 + u3 + v4 + u5 + u6)*(u1 + u2 + v3 + u4 + v5 + v6)) + (two*(u0 + v2 + v3 + u4 + v5 + u6)*(v0 + u2 + u3 + v4 + u5 + v6)) + (two*(u0 + u1 + v3 + v4 + u5 + v6)*(v0 + v1 + u3 + u4 + v5 + u6)) + (two*(v0 + u1 + u2 + v4 + v5 + u6)*(u0 + v1 + v2 + u4 + u5 + v6)) + (two*(u0 + v1 + u2 + u3 + v5 + v6)*(v0 + u1 + v2 + v3 + u5 + u6)) + (two*(v0 + u1 + v2 + u3 + u4 + v6)*(u0 + v1 + u2 + v3 + v4 + u6)) + (two*(v0 + v1 + u2 + v3 + u4 + u5)*(u0 + u1 + v2 + u3 + v4 + v5)))) ≐
    ((num 7)*((two*u0*v0) + (two*u1*v1) + (two*u2*v2) + (two*u3*v3) + (two*u4*v4) + (two*u5*v5) + (two*u6*v6)) + ((u0 + u1 + u2 + u3 + u4 + u5 + u6)*(u0 + u1 + u2 + u3 + u4 + u5 + u6) + (v0 + v1 + v2 + v3 + v4 + v5 + v6)*(v0 + v1 + v2 + v3 + v4 + v5 + v6)) + (((v1 + v2 + u3 + v4 + u5 + u6)*(v1 + v2 + u3 + v4 + u5 + u6) + (u1 + u2 + v3 + u4 + v5 + v6)*(u1 + u2 + v3 + u4 + v5 + v6)) + ((u0 + v2 + v3 + u4 + v5 + u6)*(u0 + v2 + v3 + u4 + v5 + u6) + (v0 + u2 + u3 + v4 + u5 + v6)*(v0 + u2 + u3 + v4 + u5 + v6)) + ((u0 + u1 + v3 + v4 + u5 + v6)*(u0 + u1 + v3 + v4 + u5 + v6) + (v0 + v1 + u3 + u4 + v5 + u6)*(v0 + v1 + u3 + u4 + v5 + u6)) + ((v0 + u1 + u2 + v4 + v5 + u6)*(v0 + u1 + u2 + v4 + v5 + u6) + (u0 + v1 + v2 + u4 + u5 + v6)*(u0 + v1 + v2 + u4 + u5 + v6)) + ((u0 + v1 + u2 + u3 + v5 + v6)*(u0 + v1 + u2 + u3 + v5 + v6) + (v0 + u1 + v2 + v3 + u5 + u6)*(v0 + u1 + v2 + v3 + u5 + u6)) + ((v0 + u1 + v2 + u3 + u4 + v6)*(v0 + u1 + v2 + u3 + u4 + v6) + (u0 + v1 + u2 + v3 + v4 + u6)*(u0 + v1 + u2 + v3 + v4 + u6)) + ((v0 + v1 + u2 + v3 + u4 + u5)*(v0 + v1 + u2 + v3 + u4 + u5) + (u0 + u1 + v2 + u3 + v4 + v5)*(u0 + u1 + v2 + u3 + v4 + v5)))) := by
  ipra_ring

#print axioms gram_7
end GRHPort.LegendreGram
