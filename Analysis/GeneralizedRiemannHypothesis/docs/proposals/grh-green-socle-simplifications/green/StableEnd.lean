import SocleSupport
import Mathlib.LinearAlgebra.Semisimple

namespace HallSocle
open Finset Polynomial

open scoped Classical in
/-- Application directly to a finite lattice of g-stable subspaces. The input
is the core's Hall interval recurrence for restrictions to invariant subspaces. -/
theorem end_semisimple_of_hall_weight_ne_zero {k V A : Type*}
    [CommRing k] [AddCommGroup V] [Module k V] [AddCommGroup A]
    (g : Module.End k V) [Fintype g.invtSubmodule]
    (m : g.invtSubmodule → A)
    (cancel : ∀ x ≠ ⊥, ∑ y : g.invtSubmodule with y ≤ x, m y = 0)
    (nonzero : m ⊤ ≠ 0) : g.IsSemisimple := by
  classical
  let e : g.invtSubmodule ≃o Submodule k[X] (Module.AEval' g) :=
    Module.AEval.mapSubmodule k V g
  let : Fintype (Submodule k[X] (Module.AEval' g)) :=
    Fintype.ofEquiv g.invtSubmodule e.toEquiv
  apply semisimple_of_hall_weight_ne_zero (m ∘ e.symm)
  · intro x hx
    have hy : e.symm x ≠ ⊥ := by simpa using hx
    have hsum := cancel (e.symm x) hy
    rw [sum_filter] at hsum ⊢
    rw [← e.symm.toEquiv.sum_comp
      (fun w : g.invtSubmodule ↦ if w ≤ e.symm x then m w else 0)] at hsum
    simpa [Function.comp_def] using hsum
  · simpa using nonzero
end HallSocle
