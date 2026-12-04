import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Bordering.TerminalBorderingLeadingTerm
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# The source Borel semi-invariant module

These are the polynomial action and semi-invariant module used by
`New.nabla` in the GRH source. The prefix minor and row expansion use
the same variable conventions as the coded bordering proof.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceBorel

open MvPolynomial Matrix Finset Finsupp
open TerminalBorderingLeadingTerm (prefixMinor)

open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 300000

noncomputable section

variable {Colour Row R J : Type} [CommRing R]

/-- The generic upper triangular action, omitting entries below the diagonal. -/
def borelMul (colour : Row → Colour) (b : Colour × ℕ × ℕ → R)
    (y : Row × ℕ → R) (x : Row × ℕ) : R :=
  ∑ i ∈ range (x.snd + 1), y (x.fst, i) * b (colour x.fst, i, x.snd)

/-- The original Borel semi-invariants of the given colour and weight. -/
def nabla (R : Type) [CommRing R] (c : Row → Colour) (l : Colour × ℕ →₀ ℕ) :
    Submodule R (MvPolynomial (Row × ℕ) R) :=
  (aeval (borelMul c (C ∘ X (R := R)) X)).toLinearMap.eqLocus
    ((l.prod fun p j => X (R := R) (p.fst, p.snd, p.snd) ^ j) • (aeval X).toLinearMap)

theorem mem_nabla {c : Row → Colour} {l : Colour × ℕ →₀ ℕ} {f : MvPolynomial (Row × ℕ) R} :
    f ∈ nabla R c l ↔
      ∀ (S : Type) [CommRing S] [Algebra R S] (b : Colour × ℕ × ℕ → S) (y : Row × ℕ → S),
        aeval (borelMul c b y) f =
          (l.prod fun p k => b (p.fst, p.snd, p.snd) ^ k) * aeval y f := by
  simp only [nabla, LinearMap.mem_eqLocus, AlgHom.toLinearMap_apply, LinearMap.smul_apply]
  constructor
  · intro h S _ _ b y
    let ψ : MvPolynomial (Row × ℕ) (MvPolynomial (Colour × ℕ × ℕ) R) →ₐ[R] S :=
      aevalTower (aeval b) y
    unfold borelMul
    simpa [ψ, comp_aeval_apply, borelMul, smul_eq_C_mul, map_finsuppProd] using congrArg ψ h
  · intro h
    simpa [smul_eq_C_mul, map_finsuppProd] using
      h (MvPolynomial (Row × ℕ) (MvPolynomial (Colour × ℕ × ℕ) R)) (C ∘ X) X

private instance gradedNabla (c : Row → Colour) : SetLike.GradedMonoid (nabla R c) where
  one_mem := by simp [mem_nabla]
  mul_mem l₁ l₂ f₁ f₂ hf₁ hf₂ := by
    rw [mem_nabla] at hf₁ hf₂ ⊢
    intro S _ _ b y
    simp [hf₁, hf₂, Finsupp.prod_add_index', mul_mul_mul_comm, pow_add]

/-- One column contributes one unit of weight at each of its prefix positions. -/
def columnWeight [Fintype J] (label : J → Colour) (height : J → ℕ) : Colour × ℕ →₀ ℕ :=
  ∑ j : J, ∑ i ∈ range (height j), Finsupp.single (label j, i) 1

/-- A minor on same-colour rows is a semi-invariant of the weight of its column. -/
theorem prefixMinor_mem_nabla {c : Row → Colour} {h : ℕ} {τ : Colour}
    {I : Fin h → Row} (hI : ∀ i, c (I i) = τ) :
    prefixMinor R I ∈ nabla R c (∑ i ∈ range h, Finsupp.single (τ, i) 1) := by
  rw [mem_nabla]
  intro S _ _ b y
  let Y : Matrix (Fin h) (Fin h) S := of fun s t => y (I s, t)
  let B : Matrix (Fin h) (Fin h) S := of fun s t => if s ≤ t then b (τ, s, t) else 0
  have block : (of fun s t : Fin h => borelMul c b y (I s, t)) = Y * B := by
    ext s t
    simp [Y, B, hI, sum_ite, filter_ge_eq_Iic, Nat.range_succ_eq_Iic, ← Fin.map_valEmbedding_Iic,
      borelMul, Matrix.mul_apply]
  have upper : B.BlockTriangular id := by
    intro s t hlt
    exact if_neg (not_le_of_gt hlt)
  have detB : B.det = ∏ i ∈ range h, b (τ, i, i) := by
    rw [det_of_upperTriangular upper, prod_range]
    simp [B]
  have minor_eval (y' : Row × ℕ → S) :
      aeval y' (prefixMinor R I) = (of fun s t : Fin h => y' (I s, t.val)).det := by
    simp [prefixMinor, det_apply]
  have weight : ((∑ i ∈ range h, Finsupp.single (τ, i) 1).prod
      fun (x : Colour × ℕ) (k : ℕ) => b (x.fst, x.snd, x.snd) ^ k) = ∏ i ∈ range h, b (τ, i, i) ^ 1 := by
    simp [← Finsupp.prod_finsetSum_index, pow_add]
  rw [weight]
  simp only [pow_one]
  rw [minor_eval, block, det_mul, detB, mul_comm, minor_eval]

/-- A product of prefix minors lies in the source module with their total column weight. -/
theorem prefixProduct_mem_nabla [Fintype J] {c : Row → Colour} (label : J → Colour)
    (height : J → ℕ) (I : ∀ j, Fin (height j) → Row)
    (hI : ∀ j i, c (I j i) = label j) :
    (∏ j, prefixMinor R (I j)) ∈ nabla R c (columnWeight label height) := by
  unfold columnWeight
  exact SetLike.prod_mem_graded (nabla R c)
    (fun j => ∑ i ∈ range (height j), Finsupp.single (label j, i) 1)
    (fun j => prefixMinor R (I j)) (fun j _ => prefixMinor_mem_nabla (hI j))

end

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceBorel
