import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.LinearAlgebra.Span.Basic

/-! The Gram identity can be checked on pairs of full frames. The hypothesis
is phrased as extensionality of linear maps, as in GL.ext_schur_weylEval. -/

namespace FrameExt

variable {k I V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- Two bilinear forms agreeing on ordered pairs of generators agree everywhere.
The second argument can be a different generator from the first. -/
theorem equal_forms (a : I → V) (A B : LinearMap.BilinForm k V)
    (hlin : ∀ f g : V →ₗ[k] k, (∀ i, f (a i) = g (a i)) → f = g)
    (hp : ∀ i j, A (a i) (a j) = B (a i) (a j)) : A = B := by
  have hi (i : I) : A (a i) = B (a i) := hlin _ _ (hp i)
  ext x y
  exact LinearMap.congr_fun (hlin (A.flip y) (B.flip y)
    (fun i ↦ LinearMap.congr_fun (hi i) y)) x

end FrameExt

#print axioms FrameExt.equal_forms
