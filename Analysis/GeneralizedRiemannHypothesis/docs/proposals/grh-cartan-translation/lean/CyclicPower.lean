import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.BigOperators.Module

/-! The p-th power of the translation sum in the group algebra of exponent vectors. -/
namespace CyclicPower

variable (ι : Type*) [Fintype ι] [DecidableEq ι]
variable (p : ℕ) [Fact p.Prime]

abbrev R := AddMonoidAlgebra (ZMod p) (ι → ZMod p)

noncomputable def translationSum : R ι p :=
  ∑ i : ι, AddMonoidAlgebra.single (Pi.single i 1) 1

omit [Fintype ι] [DecidableEq ι] [Fact p.Prime] in
/-- The monomial at exponent a acts by translating the basis by a. -/
theorem translate_basis (a b : ι → ZMod p) :
    (AddMonoidAlgebra.single a 1 : R ι p) * AddMonoidAlgebra.single b 1 =
      AddMonoidAlgebra.single (a + b) 1 := by simp

theorem translationSum_pow : translationSum ι p ^ p = (Fintype.card ι : R ι p) := by
  classical
  have hk (a : ι → ZMod p) : p • a = 0 := by
    ext i
    simp [nsmul_eq_mul]
  let : ExpChar (R ι p) p := ExpChar.of_injective_algebraMap' (ZMod p) p
  rw [translationSum, sum_pow_char]
  simp [AddMonoidAlgebra.single_pow, hk, ← AddMonoidAlgebra.one_def]

variable (V : Type*) [AddCommGroup V] [Module (ZMod p) V]

/-- Translation on coefficient-valued functions: the delta function at b goes to the one at b+a. -/
def translate (a : ι → ZMod p) : Module.End (ZMod p) ((ι → ZMod p) → V) where
  toFun f x := f (x - a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def translationRep : Multiplicative (ι → ZMod p) →* Module.End (ZMod p) ((ι → ZMod p) → V) where
  toFun a := translate ι p V a.toAdd
  map_one' := by ext f x; change f (x - 0) = f x; simp
  map_mul' a b := by
    ext f x
    change f (x - (a.toAdd + b.toAdd)) = f (x - a.toAdd - b.toAdd)
    rw [sub_sub]

noncomputable def raise := ∑ i : ι, translate ι p V (Pi.single i 1)

/-- Frobenius with arbitrary coefficients, including every finite p-killed coefficient module. -/
theorem raise_pow : raise ι p V ^ p = (Fintype.card ι : Module.End (ZMod p) ((ι → ZMod p) → V)) := by
  let ρ := AddMonoidAlgebra.lift (ZMod p) _ _ (translationRep ι p V)
  have h := congrArg ρ (translationSum_pow ι p)
  simpa [ρ, translationSum, raise, translationRep] using h

omit [Fact p.Prime] in
/-- In coordinates the endomorphism is the sum of pullbacks by the inverse translations. -/
theorem raise_apply (f : (ι → ZMod p) → V) (a : ι → ZMod p) :
    raise ι p V f a = ∑ i : ι, f (a - Pi.single i 1) := by
  simp [raise, LinearMap.sum_apply, translate, Finset.sum_apply]

omit [Fact p.Prime] in
/-- All coordinate permutations and coefficient-linear transformations commute with the sum. -/
theorem raise_equivariant (σ : Equiv.Perm ι) (u : Module.End (ZMod p) V)
    (f : (ι → ZMod p) → V) (a : ι → ZMod p) :
    raise ι p V (fun b ↦ u (f (b ∘ σ))) a = u (raise ι p V f (a ∘ σ)) := by
  have hstep (i : ι) : (a - Pi.single (σ i) (1 : ZMod p)) ∘ σ =
      a ∘ σ - Pi.single i 1 := by
    funext j
    by_cases h : j = i
    · subst j; simp
    · simp [Function.comp_def, Pi.single_eq_of_ne, h, σ.injective.ne h]
  simp only [raise_apply, map_sum]
  refine (Fintype.sum_equiv σ.symm _ _ fun i ↦ ?_)
  rw [← hstep (σ.symm i), σ.apply_symm_apply]

#print axioms raise_equivariant
#print axioms translationSum_pow
#print axioms raise_pow

end CyclicPower
