import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

/-!
# Mixed-radix ordering of the native raw edge input

The origin letters, terminus letters, and transitions occupy
consecutive blocks. Within each block, the column varies fastest.
-/

namespace New

set_option autoImplicit false

/-- The original origin letters, terminus letters and transition
matrix entries with their exact respective finite indices. -/
abbrev RawEdgeInput (X B H : Type) (N k : ℕ) :=
  (((X × B) × ZMod N) × Fin k × Fin k) ⊕
    ((B × ZMod N) × Fin k × Fin k) ⊕ ((X × B) × H × H)

/-- The raw origin letters have one entry per class, edge, letter,
row, and column. -/
def rawOriginCount (x b N k : ℕ) : ℕ := (x*b*N)*(k*k)

/-- The raw terminus letters have one entry per edge, letter, row,
and column. -/
def rawTerminusCount (b N k : ℕ) : ℕ := (b*N)*(k*k)

/-- The raw transitions have one entry per class, edge, row, and
column. -/
def rawTransitionCount (x b h : ℕ) : ℕ := (x*b)*(h*h)

private def flatten {A B : Type} {a b : ℕ} (e : A ≃ Fin a) (f : B ≃ Fin b) :
    A × B ≃ Fin (a*b) := (e.prodCongr f).trans finProdFinEquiv

private def combine {A B : Type} {a b : ℕ} (e : A ≃ Fin a) (f : B ≃ Fin b) :
    A ⊕ B ≃ Fin (a+b) := (e.sumCongr f).trans finSumFinEquiv

variable {X B H : Type} {x b h N k : ℕ} [NeZero N]

/-- Order the native raw input by the three source data blocks and
the specified class, edge, and transition-index orders. -/
def rawEdgeInputEquiv (ex : X ≃ Fin x) (eb : B ≃ Fin b) (eh : H ≃ Fin h) :
    RawEdgeInput X B H N k ≃
      Fin (rawOriginCount x b N k + (rawTerminusCount b N k + rawTransitionCount x b h)) :=
  let letters := (ZMod.finEquiv N).toEquiv.symm
  let ij := flatten (Equiv.refl (Fin k)) (Equiv.refl (Fin k))
  let edges := flatten ex eb
  combine (flatten (flatten edges letters) ij)
    (combine (flatten (flatten eb letters) ij) (flatten edges (flatten eh eh)))

/-- The native origin address uses the same mixed-radix order as the
arithmetic origin schedule. -/
theorem rawEdgeInputEquiv_origin (ex : X ≃ Fin x) (eb : B ≃ Fin b) (eh : H ≃ Fin h)
    (u : X) (a : B) (s : ZMod N) (i j : Fin k) :
    (rawEdgeInputEquiv ex eb eh (.inl (((u,a),s),i,j))).val =
      j.val + k*(i.val + k*((((ZMod.finEquiv N).toEquiv.symm s).val) +
        N*((eb a).val + b*(ex u).val))) := by
  change j.val + k*i.val + (k*k)*(((ZMod.finEquiv N).toEquiv.symm s).val +
    N*((eb a).val+b*(ex u).val)) = _
  ring

/-- The native terminus address starts at the exact end of the
origin block. -/
theorem rawEdgeInputEquiv_terminus (ex : X ≃ Fin x) (eb : B ≃ Fin b) (eh : H ≃ Fin h)
    (a : B) (s : ZMod N) (i j : Fin k) :
    (rawEdgeInputEquiv ex eb eh (.inr (.inl ((a,s),i,j)))).val =
      rawOriginCount x b N k + j.val + k*(i.val + k*
        (((ZMod.finEquiv N).toEquiv.symm s).val + N*(eb a).val)) := by
  change rawOriginCount x b N k + (j.val + k*i.val +
    (k*k)*(((ZMod.finEquiv N).toEquiv.symm s).val+N*(eb a).val)) = _
  ring

/-- The native transition address starts at the exact end of the
terminus block and retains the source transition row and column. -/
theorem rawEdgeInputEquiv_transition (ex : X ≃ Fin x) (eb : B ≃ Fin b) (eh : H ≃ Fin h)
    (u : X) (a : B) (i j : H) :
    (rawEdgeInputEquiv (N := N) (k := k) ex eb eh (.inr (.inr ((u,a),i,j)))).val =
      rawOriginCount x b N k + rawTerminusCount b N k + (eh j).val +
        h*((eh i).val + h*((eb a).val + b*(ex u).val)) := by
  change rawOriginCount x b N k + (rawTerminusCount b N k +
    ((eh j).val + h*(eh i).val + (h*h)*((eb a).val+b*(ex u).val))) = _
  ring

end New
