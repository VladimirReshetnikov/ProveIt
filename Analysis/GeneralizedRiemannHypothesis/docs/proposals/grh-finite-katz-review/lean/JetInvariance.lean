import FiniteRows
import TensorRows

namespace FiniteKatz

open PowerSeries
variable {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]

/-- Compatibility with source files that base-change coefficients explicitly. -/
theorem subst_map_algebraMap (G : PowerSeries R) (y : PowerSeries K)
    (hy : y.constantCoeff = 0) :
    (G.map (algebraMap R K)).subst y = G.subst y := by
  have h := HasSubst.of_constantCoeff_zero' hy
  rw [map_algebraMap_eq_subst_X, subst_comp_subst_apply HasSubst.X' h, subst_X (R := K) h]

/-- A criterion for comparing jet content with any module of coefficients. -/
theorem jetContent_le_iff (y : PowerSeries K) (hy : y.constantCoeff = 0)
    (n : ℕ) (L : Submodule R K) :
    jetContent R y n ≤ L ↔
    ∀ G : PowerSeries R, (n.factorial : K) * coeff n (G.subst y) ∈ L := by
  rw [jetContent, Submodule.span_le]
  constructor
  · intro h
    apply (all_jets_mem_iff y hy n L).2
    exact fun k _ ↦ h ⟨k, rfl⟩
  · intro h x ⟨k, hₖ⟩
    subst x
    have hG := h ((X : PowerSeries R)^k)
    rw [subst_pow (R := R) (HasSubst.of_constantCoeff_zero' hy),
      subst_X (R := R) (HasSubst.of_constantCoeff_zero' hy)] at hG
    exact hG

/-- The content depends only on the ring of substituted integral series. -/
theorem jetContent_eq_of_range_eq (y z : PowerSeries K)
    (hy : y.constantCoeff = 0) (hz : z.constantCoeff = 0)
    (hsame : Set.range (fun G : PowerSeries R ↦ G.subst y) =
      Set.range (fun G : PowerSeries R ↦ G.subst z)) (n : ℕ) :
    jetContent R y n = jetContent R z n := by
  have step {a b : PowerSeries K} (ha : a.constantCoeff = 0) (hb : b.constantCoeff = 0)
      (h : Set.range (fun G : PowerSeries R ↦ G.subst a) ⊆
        Set.range (fun G : PowerSeries R ↦ G.subst b)) :
      jetContent R a n ≤ jetContent R b n := by
    apply (jetContent_le_iff a ha n _).2
    intro G
    obtain ⟨G', hG'⟩ := h ⟨G, rfl⟩
    change G'.subst b = G.subst a at hG'
    rw [← hG']
    exact (jetContent_le_iff b hb n _).1 le_rfl G'
  exact le_antisymm (step hy hz hsame.le) (step hz hy hsame.ge)

#print axioms subst_map_algebraMap
#print axioms jetContent_le_iff
#print axioms jetContent_eq_of_range_eq

end FiniteKatz
