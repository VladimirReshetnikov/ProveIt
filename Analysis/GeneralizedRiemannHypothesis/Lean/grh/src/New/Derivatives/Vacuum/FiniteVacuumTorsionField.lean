import Lib.CM.FiniteTorsionJetField
import New.Derivatives.Vacuum.StandardDataProducts

/-!
# Bounded local coefficient fields for the vacuum-frame torsion factors

The original vacuum expansion takes a trace pairing with its tight-frame
vector, scaled by the frame denominator. A common integral numerator
bound for those trace inputs gives the period denominator used by the
finite torsion Galois-orbit bound.
-/

noncomputable section

namespace New.Parameters

open NumberField ComplexConjugate

variable {P : Parameters} {s : ℕ} {p : ℕ} [Fact p.Prime] [PadicPlace p]

/-- The rational coordinate of the shift used by the original vacuum
expansion with frame denominator b. -/
def vacuumFrameTorsionCoordinate (b : ℕ) (x w : P.E s) : P.K :=
  -Algebra.trace P.K (P.E s) (x * star w) / b

/-- The rational coordinate gives exactly the twisted shift in the
source vacuum expansion. -/
theorem vacuumFrameTorsionCoordinate_read (b : ℕ) (x w : P.E s) :
    ((vacuumFrameTorsionCoordinate b x w : P.K) : ℂ) * P.cmPeriod =
      -(P.cmPeriod / (b : ℂ) * ∑ τ : InfinitePlace (P.E s), Φ τ x * conj (Φ τ w)) := by
  change (algebraMap P.K ℂ) (-Algebra.trace P.K (P.E s) (x * star w) / (b : P.K)) * P.cmPeriod = _
  have ht : (algebraMap P.K ℂ) (Algebra.trace P.K (P.E s) (x * star w)) =
      ∑ τ : InfinitePlace (P.E s), Φ τ x * conj (Φ τ w) := by
    simpa [map_mul, map_star_CM] using (coe_trace_eq_sum (P := P) (s := s) (x * star w))
  rw [map_div₀, map_neg, map_natCast, ht]
  ring

/-- Trace integrality gives the exact common denominator after the
original frame scaling. -/
theorem mul_vacuumFrameTorsionCoordinate_mem_quadInt (b M : ℕ) (hb : 0 < b) (x w : P.E s)
    (h : IsIntegral ℤ ((M : P.E s) * (x * star w))) :
    ((M*b : ℕ) : ℂ) * ((vacuumFrameTorsionCoordinate b x w : P.K) : ℂ) ∈ quadInt P.d := by
  let t := Algebra.trace P.K (P.E s) ((M : P.E s) * (x * star w))
  have hTr : IsIntegral ℤ t := Algebra.isIntegral_trace h
  have hb' : (b : P.K) ≠ 0 := by exact_mod_cast hb.ne'
  have ht : t = (M : P.K) * Algebra.trace P.K (P.E s) (x * star w) := by
    change Algebra.trace P.K (P.E s) ((M : P.E s) * (x * star w)) = _
    rw [← map_natCast (algebraMap P.K (P.E s)), ← Algebra.smul_def, map_smul, smul_eq_mul]
  have eq : ((M*b : ℕ) : P.K) * vacuumFrameTorsionCoordinate b x w = -t := by
    rw [vacuumFrameTorsionCoordinate, ht, Nat.cast_mul]
    field_simp
  refine ⟨⟨-t, hTr.neg⟩, ?_⟩
  change (algebraMap P.K ℂ) (-t) = ((M*b : ℕ) : ℂ) *
    (algebraMap P.K ℂ) (vacuumFrameTorsionCoordinate b x w)
  simpa only [map_mul, map_natCast] using (congrArg (algebraMap P.K ℂ) eq).symm

/-- All the finite factor prefixes from a finite family of source
vacuum translates and one frame share the asserted local field. -/
theorem exists_vacuumFrameTorsionLocalCoefficientField
    {A I n : Type} [Fintype A] [Fintype I] [Fintype n]
    (b M : ℕ) (hb : 0 < b) (hM : 0 < M) (w : I → P.E s) (γ : A → n → P.E s)
    (hint : ∀ a j k, IsIntegral ℤ ((M : P.E s) * (γ a k * star (w j)))) (B : ℕ) :
    ∃ L : IntermediateField ℚ_[p] ℂ_[p], Module.Finite ℚ_[p] L ∧
      Module.finrank ℚ_[p] L ≤
        (24 * Fintype.card (ClassGroup (𝓞 P.K))) * (2*(M*b)^2)^2 ∧
      ∀ a j k, ∀ i < B,
        PowerSeries.coeff i (taylorVia ιₚ
          (P.cmCurve.twistedTranslate 1
            (-(P.cmPeriod / (b : ℂ) *
              ∑ τ : InfinitePlace (P.E s), Φ τ (γ a k) * conj (Φ τ (w j)))) P.cmCurve.θ)) ∈ L := by
  classical
  let f (t : A × I × n) := vacuumFrameTorsionCoordinate b (γ t.1 t.2.2) (w t.2.1)
  let S := Finset.univ.image f
  have hΛ {z : ℂ} : z ∈ P.cmCurve.latticeModule ↔
      ∃ a ∈ quadInt P.d, (P.cmPeriod : ℂ) * a = z := by
    rw [latticeModule_cmCurve, QuadField.mem_scaledIdeal]
    simp [quadInt]
  have hS (u : P.K) (hu : u ∈ S) : ((M*b : ℕ) : ℂ) * (u : ℂ) ∈ quadInt P.d := by
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hu
    exact mul_vacuumFrameTorsionCoordinate_mem_quadInt b M hb _ _ (hint t.1 t.2.1 t.2.2)
  obtain ⟨L, finite, degree, read⟩ :=
    P.cmCurve.exists_torsionTheta_localCoefficientField P.cmPeriod hΛ S (M*b) (Nat.mul_pos hM hb) hS B
  refine ⟨L, finite, degree, fun a j k i hi => ?_⟩
  have h : f (a, j, k) ∈ S := Finset.mem_image.mpr ⟨(a,j,k), Finset.mem_univ _, rfl⟩
  simpa only [f, vacuumFrameTorsionCoordinate_read] using read (f (a,j,k)) h i hi

end New.Parameters

end
