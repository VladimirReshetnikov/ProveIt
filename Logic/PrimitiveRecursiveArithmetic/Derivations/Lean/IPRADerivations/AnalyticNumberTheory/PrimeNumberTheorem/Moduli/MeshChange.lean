import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Moduli.PsiTheta
import IPRADerivations.Core.BoundedSums
import IPRADerivations.Probability.Independence

/-!
# Changing the mesh and the denominator of the harmonic logarithm (`pnt_ipra_constructive_2026-11-14`)

Packet: `analytic-number-theory/pnt_ipra_constructive_2026-11-14`, `pnt_ipra.tex`, §"An entirely arithmetical
statement": "`F(n) = (n²)!`, `A(n) = Σ_{j=n+1}^{n²} F(n)/j`, `L(n) = A(n)/F(n) = H_{n²} − H_n`", and §"Rational
logarithm intervals" (refinement nests the intervals). The contraction works at a large mesh `K` over a large
factorial denominator; the arithmetic statement uses the mesh `n` over `(n²)!`. Both conversions are exact
rational bounds:

* `S_denom`: `M₀! S(m, L!) = L! S(m, M₀!)` for `m ≤ M₀ ≤ L` (every `1/j`, `j ≤ M₀`, is exact over both);
  in particular `A(n) = S(n², (n²)!) − S(n, (n²)!)` is `H_{n²} − H_n` over `(n²)!`;
* `mesh_pair` (`LogRefinement.log_refine` at `b = 1`): with `G = S(KMa) − S(KM)` the refined logarithm,
  `S(Ma) − S(M) ≤ G ≤ S(Ma) − S(M) + ⌊F/M⌋`;
* `mesh_change`: through the common refinement `NK`, the logarithms of `N` at the meshes `N` and `K` differ by
  at most `⌊F/K⌋`, resp. `⌊F/N⌋`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.MeshChange

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S hB inst2_h)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicLogSquareSum (S_succ)
open LeanProofs.IPRA.AnalyticNumberTheory.PNTStageStep (pos_of_one_le)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Probability.Lotus (cmB sum_const_mul)
open LeanProofs.IPRA.Probability.Independence (cm_pt)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## The denominator -/

/-- `M₀! ⌊L!/(m+1)⌋ = L! ⌊M₀!/(m+1)⌋` for `m + 1 ≤ M₀ ≤ L`. -/
theorem quo_scale {m M0 L : PTm n} (h1 : Γ ⊢[PRAAx] le (succ m) M0) (h2 : Γ ⊢[PRAAx] le M0 L) :
    Γ ⊢[PRAAx] fact M0 * quo (fact L) (succ m) ≐ fact L * quo (fact M0) (succ m) := by
  have hm := Common.succ_pos (Γ := Γ) m
  have eM := eq_of_dvd' hm (dvd_fact h1)
  have eL := eq_of_dvd' hm (dvd_fact (le_trans h1 h2))
  ipra_lc 𝔞 (quo (fact L) (succ m)) * natEq eM - 𝔞 (quo (fact M0) (succ m)) * natEq eL

/-- `M₀! S(m, L!) = L! S(m, M₀!)` for `m ≤ M₀ ≤ L`. -/
theorem S_denom {m M0 L : PTm n} (hm : Γ ⊢[PRAAx] le m M0) (h2 : Γ ⊢[PRAAx] le M0 L) :
    Γ ⊢[PRAAx] fact M0 * S m (fact L) ≐ fact L * S m (fact M0) := by
  have hm' := Order.shift_le hm
  have h2' := Order.shift_le h2
  have shift_fact (x : PTm n) : Syn.shift (fact x) = fact (Syn.shift x) := by simp [Syn.shift]
  refine (sum_const_mul hB m (fact M0) (fact L)).eqSymm.eqTrans (Prf.eqTrans ?_ (sum_const_mul hB m (fact L) (fact M0)))
  refine sum_congr_bounded (cmB hB) (cmB hB) _ _ m (.allI (.impI ?_))
  simp only [shift_pairT, shift_fact]
  refine (cm_pt hB _ _ _).eqTrans (Prf.eqTrans ?_ (cm_pt hB _ _ _).eqSymm)
  rw [inst2_h, inst2_h]
  exact quo_scale (lt_of_lt_of_le Prf.hyp0 hm'.wk) h2'.wk

/-! ## The mesh -/

section Mesh

variable {M K a L : PTm n}

theorem mesh_pair (hM : Γ ⊢[PRAAx] le one M) (ha : Γ ⊢[PRAAx] le one a) (hK : Γ ⊢[PRAAx] le one K)
    (hL : Γ ⊢[PRAAx] le (K * (M * a)) L) :
    Γ ⊢[PRAAx] le (S (M * a) (fact L) + S (K * M) (fact L)) (S (K * (M * a)) (fact L) + S M (fact L)) ⋏
      le (S (K * (M * a)) (fact L) + S M (fact L)) (S (K * M) (fact L) + S (M * a) (fact L) + quo (fact L) M) := by
  have pM := pos_of_one_le hM
  have hMa := le_congr (Common.mul_one_right M) (.eqRefl _) (mul_le_mul_left M ha)
  have eT := eq_add_of_le hMa
  have e1 : Γ ⊢[PRAAx] succ (pred M) + monus (M * a) M ≐ M * a := (congrAdd pM.eqSymm (.eqRefl _)).eqTrans eT.eqSymm
  have hL' : Γ ⊢[PRAAx] le (K * (succ (pred M) + monus (M * a) M)) L :=
    le_congr (congrMul (.eqRefl _) e1).eqSymm (.eqRefl _) hL
  have lr := log_refine (pos_of_one_le hK) hL'
  have s1 := natEq (congrAp2 (sumF hB) e1 (.eqRefl (fact L)))
  have s2 := natEq (congrAp2 (sumF hB) (congrMul (.eqRefl K) pM.eqSymm) (.eqRefl (fact L)))
  have s3 := natEq (congrAp2 (sumF hB) (congrMul (.eqRefl K) e1) (.eqRefl (fact L)))
  have s4 := natEq (congrAp2 (sumF hB) pM.eqSymm (.eqRefl (fact L)))
  have c1 := Prf.andE₁ lr
  have c2 := Prf.andE₂ lr
  have hm : Γ ⊢[PRAAx] le (pred M + monus (M * a) M) (succ (pred M) + monus (M * a) M) := by ipra_le 1
  have sm := S_mono (fact L) hm
  have ss := natEq (S_succ (Γ := Γ) (pred M) (fact L))
  have sq := natEq (congrAp2 quoF (.eqRefl (fact L)) pM.eqSymm)
  refine .andI ?_ ?_
  · ipra_le sl c1 with s1 + s2 - s3 - s4
  · ipra_le sl c2 + sl sm with s3 + s4 - s2 - s1 - ss - sq

/-- The logarithms of `N` at the meshes `N` and `K`, over the common denominator `L!`, `L ≥ KN²`. -/
theorem mesh_change {N : PTm n} (hN : Γ ⊢[PRAAx] le one N) (hK : Γ ⊢[PRAAx] le one K)
    (hL : Γ ⊢[PRAAx] le (K * (N * N)) L) :
    Γ ⊢[PRAAx] le (S (N * N) (fact L) + S K (fact L)) (S (K * N) (fact L) + S N (fact L) + quo (fact L) K) ⋏
      le (S (K * N) (fact L) + S N (fact L)) (S (N * N) (fact L) + S K (fact L) + quo (fact L) N) := by
  have p1 := mesh_pair hN hN hK hL
  have hL2 : Γ ⊢[PRAAx] le (N * (K * N)) L :=
    le_congr (by ipra_ring) (.eqRefl _) hL
  have p2 := mesh_pair hK hN hN hL2
  have g := natEq (congrAp2 (sumF hB) (show Γ ⊢[PRAAx] K * (N * N) ≐ N * (K * N) by ipra_ring)
    (.eqRefl (fact L)))
  have k := natEq (congrAp2 (sumF hB) (show Γ ⊢[PRAAx] N * K ≐ K * N by ipra_ring)
    (.eqRefl (fact L)))
  refine .andI ?_ ?_
  · ipra_le sl (Prf.andE₁ p1) + sl (Prf.andE₂ p2) with g + k
  · ipra_le sl (Prf.andE₁ p2) + sl (Prf.andE₂ p1) with g + k

end Mesh

end LeanProofs.IPRA.AnalyticNumberTheory.MeshChange

export_ipra AnalyticNumberTheory.MeshChange (S_denom)
