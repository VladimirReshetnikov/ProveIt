import IPRADerivations.AnalyticNumberTheory.GRH.RightGridVertexTranslation

/-! The original grid only activates columns at or to the right of
one half. Its literal rational queries therefore have a stronger
Taylor radius than the generic report-strip queries. -/

set_option autoImplicit false
set_option maxHeartbeats 130000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorActiveRadius

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (code normSq normSq_code eval_re_code eval_im_code)
open GaussianRationalMetric (bounded bounded_of_cleared)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorCoefficientProgram (anchor)
open RightGridVertexTranslation (vertexNumerator centered_vertex_represents)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-- The actual vertex with real part in `[1/2, 4]` has centered
rational radius at most `A - 1/4` over the full report height. -/
theorem centered_vertex_quarter_gap (J S H i j : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hl : Γ ⊢[PRAAx] le S (two*i))
    (hr : Γ ⊢[PRAAx] le i (num 4*S)) (hj : Γ ⊢[PRAAx] le j (two*(H*S)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) : Γ ⊢[PRAAx]
    bounded (centeredVertex J S H i j) (monus (num 4*anchor J) one) (num 4) := by
  let A := anchor J
  let G := monus (num 4*A) two
  let R := monus (num 4*A) one
  let X := monus (S*A) i
  let Y := S*H
  let Z := code (ZT.ofNat zero) ⟨j,Y⟩
  have ha : Γ ⊢[PRAAx] A ≐ num 1024*((J+num 12)*(J+num 12)) :=
    congrMul (pw_numeral 2 10) (Common.pw_two _)
  have hq : Γ ⊢[PRAAx] le (num 4) A := by
    have hJ : Γ ⊢[PRAAx] le one (J+num 12) :=
      le_trans (Common.one_le_succ (num 11)) (le_add_left (num 12) J)
    have hsquare := Common.mul_le_mul hJ hJ
    have hk : Γ ⊢[PRAAx] le (num 4) (num 1024*((J+num 12)*(J+num 12))) := by
      ipra_le 1024*sl hsquare + sl (zero_le (num 1020))
    exact le_congr (.eqRefl _) ha.eqSymm hk
  have hA : Γ ⊢[PRAAx] le i (S*A) :=
    le_trans hr (le_congr (mul_comm _ _) (.eqRefl _) (mul_le_mul_left S hq))
  have h4 : Γ ⊢[PRAAx] le (num 4*num 4) (num 4*A) := mul_le_mul_left (num 4) hq
  have hG : Γ ⊢[PRAAx] le two (num 4*A) :=
    le_trans (le_of_eq_add (d := num 14) (by ipra_ring)) h4
  have hR : Γ ⊢[PRAAx] le one (num 4*A) := le_trans Common.one_le_two hG
  have ex := natEq (eq_add_of_le hA)
  have eg := natEq (eq_add_of_le hG)
  have er := natEq (eq_add_of_le hR)
  ipra_simps
  have hX : Γ ⊢[PRAAx] le (num 4*X) (G*S) := by
    ipra_le 2*sl hl using
      try dsimp only [X,G]
      try ipra_simps
      linear_combination 4*ex - 𝔞 S*eg
  have hY : Γ ⊢[PRAAx] le (normSq Z) (Y*Y) := by
    ipra_le 𝔞 j*sl hj using
      simp only [Z, normSq_code, ZT.toZ_ofNat]
      simp only [ZT.toZ]
      dsimp only [Y]
      ipra_simps
      ring
  have hGrow : Γ ⊢[PRAAx] le (num 16*(H*H)) (two*G+one) := by
    have hH' : Γ ⊢[PRAAx] le H (J+num 12) :=
      le_trans hH (le_of_eq_add (d := num 4) (by ipra_ring))
    have hH2 := Common.mul_le_mul hH' hH'
    have ea := natEq ha
    ipra_simps
    ipra_le 16*sl hH2 + 1008*sl (zero_le ((J+num 12)*(J+num 12)))
      + 6*sl (zero_le A) + sl hq + sl (zero_le one) using
      try dsimp only [G]
      try ipra_simps
      linear_combination ea - 2*eg
  have hRNext : Γ ⊢[PRAAx] R ≐ G+one := by
    apply deriveNat
    dsimp only [R,G]
    ipra_simps
    linear_combination eg-er
  have eNorm : Γ ⊢[PRAAx] normSq (vertexNumerator J S H i j) ≐ X*X+normSq Z := by
    apply deriveNat
    ipra_simps
    simp only [vertexNumerator, Z, normSq_code, ZT.toZ_ofNat]
    simp only [ZT.toZ]
    dsimp only [A,X,Y] at ex ⊢
    ipra_simps
    rw [ex]
    ring
  apply bounded_of_cleared _ _ _ _ _ hS (Common.one_le_succ (num 3)) (centered_vertex_represents J S H i j hS)
  have eNorm' := natEq eNorm
  have eNext := natEq hRNext
  ipra_simps
  have hx2 := Common.mul_le_mul hX hX
  have hg := mul_le_mul_right (S*S) hGrow
  ipra_le sl hx2 + 16*sl hY + sl hg using
    dsimp only [R] at eNext
    try ipra_simps
    rw [eNorm', eNext]
    try dsimp only [Y]
    try ipra_simps
    ring

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorActiveRadius
