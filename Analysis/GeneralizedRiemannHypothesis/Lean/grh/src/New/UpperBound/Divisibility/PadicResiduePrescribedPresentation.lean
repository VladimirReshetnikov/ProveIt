import New.UpperBound.Divisibility.PadicResidueHenselian
import New.UpperBound.Divisibility.PadicResidueMonicPresentation
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Realize a prescribed monic relation in the actual local ring

An irreducible residue polynomial of the local degree has a generating
root in the actual residue field. Hensel lifting gives a power basis
of the same integral closure with the prescribed relation.
-/

noncomputable section

namespace New

open Padic IsLocalRing Polynomial Module

set_option autoImplicit false
set_option maxHeartbeats 700000

variable {p : ℕ} [Fact p.Prime]
  (L : IntermediateField ℚ_[p] (PadicAlgCl p)) [Module.Finite ℚ_[p] L]

private abbrev Integers := integralClosure ℤ_[p] L

/-- Any monic lift of an irreducible polynomial of the actual local
degree presents the original integral closure in the unramified case. -/
theorem exists_padicResiduePrescribedPresentation
    (uniformizer : ∀ x : Integers L, ¬IsUnit x ↔ (p : Integers L) ∣ x)
    (F : ℤ_[p][X]) (hMonic : F.Monic) (hDegree : F.natDegree = finrank ℚ_[p] L)
    (hIrred : Irreducible (F.map (residue ℤ_[p]))) :
    Nonempty (IsAdjoinRootMonic (Integers L) F) := by
  let S := Integers L
  let : HenselianLocalRing S := padicIntegralClosure_henselian_of_uniformizer L uniformizer
  let K := ResidueField ℤ_[p]
  let E := ResidueField S
  let g := F.map (residue ℤ_[p])
  let b := padicResidueBasis L
  let : Module.Free ℤ_[p] S := Module.Free.of_basis b
  let : Module.Finite ℤ_[p] S := Module.Finite.of_basis b
  have inj : Function.Injective (algebraMap ℤ_[p] S) := by
    intro a b eq
    have h := congrArg (fun x : S ↦ (x : L)) eq
    exact PadicInt.coe_inj.mp ((algebraMap ℚ_[p] L).injective h)
  let : FaithfulSMul ℤ_[p] S := (faithfulSMul_iff_algebraMap_injective _ _).2 inj
  let : IsLocalHom (algebraMap ℤ_[p] S) := (show (algebraMap ℤ_[p] S).IsIntegral from
    fun x ↦ Algebra.IsIntegral.isIntegral x).isLocalHom inj
  have hMax : maximalIdeal S = Ideal.span {(p : S)} := by
    ext a
    rw [mem_maximalIdeal, mem_nonunits_iff, Ideal.mem_span_singleton]
    exact uniformizer a
  let : Algebra.FormallyUnramified ℤ_[p] S := Algebra.FormallyUnramified.of_map_maximalIdeal (by
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.map_span, Set.image_singleton, map_natCast, hMax])
  let : Finite K := Finite.of_injective PadicInt.residueField PadicInt.residueField.injective
  let : Finite (PadicResidueQuotient L 1) := Finite.of_surjective _ (padicResidueQuotient_bijective L 1).surjective
  have eqIdeal : maximalIdeal S = padicResidueIdeal L 1 := by
    simpa only [padicResidueIdeal, pow_one] using hMax
  let eqQuot : E ≃+* PadicResidueQuotient L 1 := Ideal.quotEquivOfEq eqIdeal
  let : Finite E := Finite.of_injective eqQuot eqQuot.injective
  have cardK : Nat.card K = p := (Nat.card_congr PadicInt.residueField.toEquiv).trans (Nat.card_zmod p)
  have cardE : Nat.card E = p^finrank ℚ_[p] L := by
    rw [Nat.card_congr eqQuot.toEquiv,
      ← Nat.card_congr (Equiv.ofBijective _ (padicResidueQuotient_bijective L 1)),
      Nat.card_fun, Nat.card_zmod, Nat.card_fin, pow_one]
  have dimE : finrank K E = finrank ℚ_[p] L := by
    apply (Nat.pow_right_injective (Fact.out : p.Prime).one_lt)
    calc
      p^finrank K E = Nat.card E := by rw [Module.natCard_eq_pow_finrank (K := K), cardK]
      _ = _ := cardE
  let : Fact (Irreducible g) := ⟨hIrred⟩
  have gMonic : g.Monic := hMonic.map _
  let pb := AdjoinRoot.powerBasis' gMonic
  have dimA : finrank K (AdjoinRoot g) = finrank K E := by
    rw [pb.finrank, show pb.dim = g.natDegree from rfl, hMonic.natDegree_map, hDegree, dimE]
  obtain ⟨emb⟩ := FiniteField.nonempty_algHom_of_finrank_dvd
    (F := K) (K := AdjoinRoot g) (L := E) (dimA ▸ dvd_refl (finrank K E))
  let : FiniteDimensional K (AdjoinRoot g) := pb.finite
  have surj : Function.Surjective emb :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dimA (f := emb.toLinearMap)).1 emb.injective
  let u := emb (AdjoinRoot.root g)
  have uRoot : aeval u g = 0 := AdjoinRoot.aeval_algHom_eq_zero g emb
  have uSepar : aeval u g.derivative ≠ 0 := (PerfectField.separable_of_irreducible hIrred).aeval_derivative_ne_zero uRoot
  have uGen : Algebra.adjoin K {u} = ⊤ := by
    rw [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.range_eq_top]
    intro x
    obtain ⟨v, rfl⟩ := surj x
    obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective v
    refine ⟨q, ?_⟩
    rw [show u = emb (AdjoinRoot.root g) from rfl,
      aeval_algHom_apply, AdjoinRoot.aeval_eq]
  have evalMap (Q : ℤ_[p][X]) : aeval u (Q.map (residue ℤ_[p])) =
      aeval u (Q.map (algebraMap ℤ_[p] S)) := by
    simp only [aeval_def, eval₂_map]
    rfl
  have fRoot : aeval u (F.map (algebraMap ℤ_[p] S)) = 0 := (evalMap F).symm.trans uRoot
  have fSep : aeval u (F.map (algebraMap ℤ_[p] S)).derivative ≠ 0 := by
    rw [derivative_map, ← evalMap, ← derivative_map]
    exact uSepar
  have lift := ((HenselianLocalRing.TFAE S).out 1 2).mp
    (padicIntegralClosure_henselian_of_uniformizer L uniformizer)
  obtain ⟨x, xRoot, xBar⟩ := lift _ (hMonic.map _) u fRoot fSep
  have xGen := (adjoin_residue_eq_top_iff_adjoin_eq_top (R := ℤ_[p]) x).mp (xBar ▸ uGen)
  let r := IsAdjoinRootMonic.mkOfAdjoinEqTop' xGen
  have hDiv : minpoly ℤ_[p] x ∣ F := r.map_eq_zero_iff.mp (by
    change aeval x F = 0
    simpa only [Polynomial.IsRoot, eval_map, aeval_def] using xRoot)
  have dRank : (minpoly ℤ_[p] x).natDegree = finrank ℚ_[p] L := r.finrank.symm.trans (by
    simpa only [Fintype.card_fin] using Module.finrank_eq_card_basis b)
  have eq : F = minpoly ℤ_[p] x :=
    eq_of_monic_of_dvd_of_natDegree_le r.monic hMonic hDiv (hDegree.trans dRank.symm).le
  exact ⟨eq.symm ▸ r⟩

end New

end
