import New.UpperBound.Objects.Columns
import New.Reduction.IntegralTargetForms

/-!
# Homogeneous phase changes in the source theta lifts

Changing the scale or the normalized vacuum multiplies the corresponding
source edge by its prescribed homogeneous scalar. The phase for a chain
is the product of its edge scalars and is independent of every point and
translation index in the finite kernel sum.
-/

noncomputable section

namespace New

open NumberField Finset Matrix

open scoped BigOperators

section Kernel

variable {E n n' S : Type} [Field E] [CMType E] [Fintype n] [Fintype n']
    [DecidableEq n] [DecidableEq n'] [AddCommGroup S] [Module ℂ S]
    {κ : InfinitePlace E → ℕ → ℕ} {e ea eb : InfinitePlace E → ℤ} {K : Subgroup (Gf E n)}

/-- Multiply the jet map by a scalar, keeping the actual Weil action. -/
def Kernel.scaleJets (k : Kernel n n' κ e ea K S) (u : ℂ) : Kernel n n' κ e ea K S where
  ω := k.ω
  jetMap := u • k.jetMap
  equivariant g h f v := by
    simpa only [LinearMap.smul_apply, map_smul] using
      congrArg (fun z => u • z) (k.equivariant g h f v)
  isOpen_stabilizer := k.isOpen_stabilizer

/-- The scalar in the jet map factors out of the actual class integral. -/
theorem Kernel.scaleJets_lift [IsLevel K] (k : Kernel n n' κ e ea K S) (u : ℂ)
    (Φ : S) (φ : AlgForm n κ e) : (k.scaleJets u).lift Φ φ = u • k.lift Φ φ := by
  ext h : 2
  exact classIntegral_map_mul_right (DistribSMul.toAddMonoidHom _ u) 1
    (k.integrand_mem_smoothInvariants Φ φ h) (by simp [Kernel.scaleJets])

private theorem kernel_eq_of_action_and_jet {k l : Kernel n n' κ e ea K S}
    (hAction : k.ω = l.ω) (hJet : k.jetMap = l.jetMap) : k = l := by
  cases k
  cases l
  cases hAction
  cases hJet
  rfl

variable [WeilData E]

/-- The actual Schur matrix at a changed period scale uses the same
homogeneous box count as in the source one-scale formula. -/
theorem schurJet_jetSeries_mul_scale (hκ : IsLiftWeight n n' κ eb e) (u c : ℂ)
    (f : 𝒮 ((stdSpace E n).hom (stdSpace E n'))) :
    schurJet κ (Space.jetSeries ((stdSpace E n).hom (stdSpace E n')) (u*c) f) =
      u ^ boxes κ (Fintype.card n') •
        schurJet κ (Space.jetSeries ((stdSpace E n).hom (stdSpace E n')) c f) := by
  rw [schurJet_jetSeries_eq_smul hκ (u*c), schurJet_jetSeries_eq_smul hκ c, mul_pow, smul_smul]

/-- The compact theta kernel at the changed scale has its original Weil
action and the corresponding homogeneous change in its literal jet map. -/
theorem thetaKernel_mul_scale (hκ : IsLiftWeight n n' κ eb e) (u c : ℂ) {a b : AutChar E}
    {ψ ψ' : (w : FinPlace E) → MulChar (ResField w) ℂ}
    (ha : a.HasWeight ea ψ) (hb : b.HasWeight eb ψ') :
    thetaKernel hκ (u*c) ha hb K =
      (thetaKernel hκ c ha hb K).scaleJets (u ^ boxes κ (Fintype.card n')) := by
  apply kernel_eq_of_action_and_jet
  · rfl
  · apply LinearMap.ext
    intro f
    change Matrix.toLin' (schurJet κ (Space.jetSeries ((stdSpace E n).hom (stdSpace E n')) (u*c) f.val)) =
      u ^ boxes κ (Fintype.card n') •
        Matrix.toLin' (schurJet κ (Space.jetSeries ((stdSpace E n).hom (stdSpace E n')) c f.val))
    rw [schurJet_jetSeries_mul_scale hκ, map_smul]

end Kernel

section Chain

variable {E : Type} [Field E] [CMType E] {n S : ℕ → Type}
    [∀ j, Fintype (n j)] [∀ j, DecidableEq (n j)]
    [∀ j, AddCommGroup (S j)] [∀ j, Module ℂ (S j)] {κ : InfinitePlace E → ℕ → ℕ}
    {e : ℕ → InfinitePlace E → ℤ} {K : (j : ℕ) → Subgroup (Gf E (n j))}
    (k : ∀ j, Kernel (n j) (n (j+1)) κ (e j) (e (j+1)) (K j) (S j)) [∀ j, IsLevel (K j)]

/-- Simultaneous phase changes to the finite kernel path factor as one
scalar, including any scalar changes in the finite vacuum data. -/
theorem chain_scaled_jets_and_data (u v : ℕ → ℂ) (Φ : ∀ j, S j) (φ : AlgForm (n 0) κ (e 0))
    (m : ℕ) :
    chain (fun j => (k j).scaleJets (u j)) (fun j => v j • Φ j) m φ =
      (∏ j ∈ range m, u j * v j) • chain k Φ m φ := by
  induction m with
  | zero => simp [chain, compUpTo]
  | succ m ih =>
    simp only [chain, compUpTo_succ_apply] at ih ⊢
    rw [ih, Kernel.scaleJets_lift]
    simp [map_smul, Finset.prod_range_succ, smul_smul, mul_assoc, mul_comm]

end Chain

namespace Data

variable {P : Parameters} {D : Data P}

/-- Rescale the literal normalization of the translated integral
vacuum and keep its original Heisenberg operator. -/
theorem translateDatum_mul_vacuumScale (v : ℂ) (x : D.Translations) (j : ℕ) :
    (D.homX j).heisenbergFinPart (x j)
      ⟨(v*P.vacuumScale D.towerExp) ^ Fintype.card (D.X (j+1) × D.X j) • (D.homX j).vacElem,
        SMulMemClass.smul_mem _ (by simp)⟩ =
    v ^ Fintype.card (D.X (j+1) × D.X j) • D.translateDatum x j := by
  unfold translateDatum Parameters.intVacuum
  rw [← map_smul]
  apply congrArg _
  apply Subtype.ext
  simp only [mul_pow, Submodule.coe_smul_of_tower, smul_smul]

/-- The homogeneous scalar for the first m edges of the original upper
chain when its jet scale and rank-one vacuum scale acquire phases u and v. -/
def upperChainPhase (u v : ℂ) : ℂ :=
  ∏ j ∈ range D.m,
    u ^ boxes D.columnCount (Fintype.card (D.X (j+1))) *
      v ^ Fintype.card (D.X (j+1) × D.X j)

/-- On the original finite weak-chain expansion, the two source scale
changes factor through restriction as a scalar independent of the
class labels and the support point. -/
theorem restrictedChain_scaled_phases (ϑ : D.TameChar) (Ψ : D.Translations →₀ ℂ)
    (φ : D.SourceForm) (u v : ℂ) :
    D.restrictToY
      ((Ψ.sum fun x c => c • chain
        (fun j => (D.liftKernel ϑ j).scaleJets (u ^ boxes D.columnCount (Fintype.card (D.X (j+1)))))
        (fun j => v ^ Fintype.card (D.X (j+1) × D.X j) • D.translateDatum x j) D.m) φ.val) =
      D.upperChainPhase u v • D.restrictedChain ϑ Ψ φ := by
  change D.restrictToY _ = D.upperChainPhase u v •
    D.restrictToY ((Ψ.sum fun x c => c • chain (D.liftKernel ϑ) (D.translateDatum x) D.m) φ.val)
  rw [← map_smul]
  apply congrArg D.restrictToY
  simp only [Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum,
    chain_scaled_jets_and_data]
  apply Finset.sum_congr rfl
  intro x _
  rw [upperChainPhase, smul_comm]

end Data

/-- Unit rescaling independently in each column preserves the determinant
of the Gram matrix formed using the actual fixed value metric. -/
theorem det_value_gram_mul_unit_columns {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (G : Matrix I I ℂ) (X : Matrix I J ℂ) (u : J → ℂ) (hu : ∀ j, ‖u j‖ = 1) :
    ((X * Matrix.diagonal u)ᴴ * G * (X * Matrix.diagonal u)).det = (Xᴴ * G * X).det := by
  have shape : (X * Matrix.diagonal u)ᴴ * G * (X * Matrix.diagonal u) =
      (Matrix.diagonal u)ᴴ * (Xᴴ * G * X) * Matrix.diagonal u := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [shape, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_diagonal, star_prod]
  have hProd : (∏ j, star (u j)) * (∏ j, u j) = 1 := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one fun j _ => ?_
    simpa [← Complex.sq_norm, hu j, mul_comm] using (Complex.mul_conj (u j))
  calc
    _ = (Xᴴ * G * X).det * ((∏ j, star (u j)) * (∏ j, u j)) := by ring
    _ = _ := by rw [hProd, mul_one]

private theorem formGram_eq_value_matrix {I J : Type} [Fintype I]
    (G : Matrix I I ℂ) (v : J → I → ℂ) :
    formGram G v = (Matrix.of v)ᵀᴴ * G * (Matrix.of v)ᵀ := by
  rw [Matrix.mul_assoc]
  ext i j
  simp [formGram, Matrix.mul_apply, dotProduct, mulVec]

/-- Multiplying each lifted form by its own unit phase preserves the
actual terminal Gram determinant at each marked complex embedding. -/
theorem TwistedLattice.det_formGram_conjCoord_phase {V T J : Type}
    [AddCommGroup V] [Module ℂ V] [One T] [Fintype J] [DecidableEq J]
    (L : TwistedLattice V T) (σ : ℂ ≃+* ℂ) (y : J → V) (u : J → ℂ)
    (hu : ∀ j, ‖σ (u j)‖ = 1) :
    (formGram (L.gramMatrix.map (↑)) (fun j => L.conjCoord σ (u j • y j))).det =
      (formGram (L.gramMatrix.map (↑)) (L.conjCoord σ ∘ y)).det := by
  classical
  let X := (Matrix.of (L.conjCoord σ ∘ y))ᵀ
  have eq : (Matrix.of (fun j => L.conjCoord σ (u j • y j)))ᵀ =
      X * Matrix.diagonal (fun j => σ (u j)) := by
    ext i j
    simp [X, Matrix.mul_diagonal, TwistedLattice.conjCoord, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [formGram_eq_value_matrix, formGram_eq_value_matrix, eq]
  exact det_value_gram_mul_unit_columns _ X _ hu

/-- The covolume condition used for the actual completed Gram
determinant is unchanged by roots of unity in each column. -/
theorem TwistedLattice.covolumeLe_phase_iff {V T J : Type}
    [AddCommGroup V] [Module ℂ V] [One T] [Fintype J] [DecidableEq J]
    (L : TwistedLattice V T) (y : J → V) (u : J → ℂ) (hu : ∀ j, IsOfFinOrder (u j)) (c : ℝ) :
    L.CovolumeLe (fun j => u j • y j) c ↔ L.CovolumeLe y c := by
  have eq (σ : ℂ ≃+* ℂ) := L.det_formGram_conjCoord_phase σ y u
    (fun j => ((σ : ℂ →* ℂ).isOfFinOrder (hu j)).norm_eq_one)
  constructor
  · intro h σ
    exact (eq σ) ▸ h σ
  · intro h σ
    exact (eq σ).symm ▸ h σ

end New

end
