import New.Derivatives.Vacuum.RankOneFourierPhase
import New.Derivatives.Vacuum.IntegralVacuum

/-!
# Exact rational readback of the rank-one vacuum Fourier witness

The original Fourier inversion supplies rational translates in the
vacuum lattice and its `q₁`-inverse. Keeping those representatives
exposes the scalar-normalized finite samples as finite products and
sums of the original CM theta factors and additive phases.
-/

noncomputable section

namespace New.Parameters

open NumberField Space Finset Fintype stdLattice

variable (P : Parameters) (s : ℕ)

/-- The finite adelic sample used by the original theta dictionary. -/
def rankOneVacuumSample (ξ : P.E s) : ℂ :=
  (stdSpace (P.E s) Unit).vacElem (finVec (finiteImage (fun _ : Unit => ξ)))

/-- The finite adelic coordinate of a rational rank-one vector. -/
def rankOneFiniteImage (ξ : P.E s) : 𝔸f (P.E s) := finiteImage (fun _ : Unit => ξ) ()

/-- A summand in the original Fourier-averaged vacuum at the rational
sample `ξ`, retaining the literal additive phase and all torsion factors. -/
def rankOneVacuumFourierSummand (γ b ξ : P.E s) : ℂ :=
  selfDualAddChar (P.E s) (rankOneFourierPhaseArgument
    (P.rankOneFiniteImage s γ) (P.rankOneFiniteImage s b) (P.rankOneFiniteImage s ξ)) *
    ∏ k : Fin (P.q₁ s),
      zetaCoordThetaTranslate P.cmCurve P.cmPeriod k (ξ + (γ + b)) 0 ^ P.q₁ s

/-- A nonzero scalar-normalized rank-one vacuum obtained by the
original Fourier averaging argument, with the rational representatives
retained for finite arithmetic readbacks. -/
structure RankOneVacuumFourierWitness (Γ : Type) [Fintype Γ] (c : ℂ) where
  nonzero : c ≠ 0
  gamma : Γ → P.E s
  shift : P.E s
  gamma_mem (j : Γ) : (fun _ : Unit => gamma j) ∈ idealLattice (P.E s) Unit
  q_mul_shift_mem : (fun _ : Unit => (P.q₁ s : P.E s) * shift) ∈ idealLattice (P.E s) Unit
  card_gamma : Fintype.card Γ = (P.q₁ s ^ 2) ^ Core.numInfPlaces (P.E s)
  read_sample (ξ : P.E s) : c * P.rankOneVacuumSample s ξ =
    ∑ j, P.rankOneVacuumFourierSummand s (gamma j) shift ξ
  norm_le_one (p : ℕ) [Fact p.Prime] [PadicPlace p] (x : Unit → 𝔸f (P.E s)) :
    ‖ιₚ (c * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ ≤ 1

/-- Extract the same Fourier comparison used in the proof of existence
of the source integral vacuum and preserve its rational sample formula. -/
theorem exists_rankOneVacuumFourierWitness :
    ∃ (Γ : Type) (_ : Fintype Γ) (c : ℂ), Nonempty (P.RankOneVacuumFourierWitness s Γ c) := by
  let N := P.q₁ s
  let V := stdSpace (P.E s) Unit
  obtain ⟨F, hF⟩ := exists_isThetaProduct_cmCurve (P := P) (s := s) V
  obtain ⟨Y, Γ, _, _, y, γ, c, hy, hγ, hCard, hAverage, hInversion⟩ :=
    V.exists_fourier_coefficients (δ := (N : P.E s)) (N := N^2)
      (by simp) (NeZero.ne _) (by simp [sq]) (by simpa [N] using hF.isThetaFunction)
  obtain ⟨i, hi⟩ : ∃ i : Y, c i ≠ 0 := by
    by_contra! hz
    simpa [hz, hF.theta_eq_one, NeZero.ne] using (congrArg V.θ hInversion).symm
  let b := -y i ()
  let a (j : Γ) := γ j ()
  have hb : (fun _ : Unit => (N : P.E s) * b) ∈ idealLattice (P.E s) Unit := by
    simpa [b, Pi.neg_def] using neg_mem (hy i)
  have ha (j : Γ) : (fun _ : Unit => a j) ∈ idealLattice (P.E s) Unit := by
    have eq : (fun _ : Unit => a j) = γ j := funext fun t => by cases t; rfl
    rw [eq]
    exact hγ j
  have hAv : c i • V.vacElem = ∑ j : Γ,
      V.finHeisenbergOp (finiteImage (fun _ : Unit => a j))
        (V.ϱ (finVec (finiteImage (fun _ : Unit => b))) F) := by
    have eqA (j : Γ) : (fun _ : Unit => a j) = γ j := funext fun t => by cases t; rfl
    have eqB : (fun _ : Unit => b) = -y i := funext fun t => by cases t; rfl
    simpa only [eqA, eqB] using hAverage i
  refine ⟨Γ, inferInstance, c i, ⟨hi, a, b, ha, hb, ?_, fun ξ => ?_, fun p _ _ x => ?_⟩⟩
  · simpa [N, Core.numInfPlaces, Fintype.card_prod] using hCard
  · have eq (t : P.E s) : finiteImage (fun _ : Unit => t) =
        (fun _ => P.rankOneFiniteImage s t) := funext fun u => by cases u; rfl
    have hAdd (v w : P.E s) : P.rankOneFiniteImage s (v + w) =
        P.rankOneFiniteImage s v + P.rankOneFiniteImage s w := by
      unfold rankOneFiniteImage
      rw [show (fun _ : Unit => v + w) = (fun _ => v) + (fun _ => w) from rfl, map_add]
      rfl
    have hFValue (t : P.E s) : F (finVec (finiteImage (fun _ : Unit => t))) =
        ∏ k : Fin (P.q₁ s), zetaCoordThetaTranslate P.cmCurve P.cmPeriod k t 0 ^ P.q₁ s := by
      rw [← theta_rho, hF.theta_translate]
      simp
    change c i * V.vacElem (finVec (finiteImage (fun _ : Unit => ξ))) = _
    rw [← V.smul_apply, hAv, ← theta_rho]
    simp only [map_sum, theta_rho, eq]
    apply Finset.sum_congr rfl
    intro j _
    rw [V.rankOne_finHeisenberg_translate_value, ← hAdd, ← hAdd, ← eq, hFValue]
    rfl
  · exact V.norm_mul_vacElem_le_one_of_eq_sum (hF.norm_le_one p) hAv x

end New.Parameters

end
