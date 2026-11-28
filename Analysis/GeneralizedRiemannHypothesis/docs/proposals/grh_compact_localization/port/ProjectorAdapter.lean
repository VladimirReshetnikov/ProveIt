import Lib.Adelic.TraceFormula.CoprimeFactors

namespace New.ProjectorAdapter
open Polynomial Matrix Multiplicative

variable {n k : Type} [Fintype n] [DecidableEq n] [CommRing k]

/-- The polynomial parameter is taken on the ambient space, before restricting to any fiber. -/
noncomputable def difference (p : k[X]) (u g : Matrix n n k) : Matrix n n k :=
  aeval (g * u) p - aeval g p

set_option maxHeartbeats 1000000 in
/-- Every point of the exact *column-space* fiber has the prescribed conjugator.
The inverse of the radical element of parameter D sends g to its right translate. -/
theorem conjugate_on_image_fiber {ε : Matrix n n k} (hε : IsIdempotentElem ε)
    (p : k[X]) (g : GL n k) (Z : Multiplicative (Matrix n n k))
    (hp : IsIdempotentElem (aeval g.1 p)) (hf : columnSpace (aeval g.1 p) = columnSpace ε) :
    let u := radicalHom hε Z
    let D := difference p u.1 g.1
    let t := radicalHom hε (ofAdd D)
    t⁻¹ * g * t = g * u := by
  let u := radicalHom hε Z
  let t := radicalHom hε (ofAdd (difference p u.1 g.1))
  have hc : SemiconjBy t (g * u) g :=
    semiconjBy_radicalHom_aeval_sub (p := p) (g := g) (x := g * u) hε (mul_eq_of_columnSpace_eq hε hf)
      (mul_eq_of_columnSpace_eq hp hf.symm) 1 Z (by simp [u])
  change t⁻¹ * g * t = g * u
  rw [mul_assoc, ← hc.eq, inv_mul_cancel_left]

/-- On the characteristic-polynomial locus the idempotence hypothesis follows from Bézout. -/
theorem conjugate_on_primary_fiber {F : Type} [Field F]
    {ε : Matrix n n F} (hε : IsIdempotentElem ε) (g : GL n F) (Z : Multiplicative (Matrix n n F))
    {A B u v : F[X]} (bez : u*A + v*B = 1) (hg : g.1.charpoly = A*B)
    (hf : columnSpace (aeval g.1 (v*B)) = columnSpace ε) :
    let N := radicalHom hε Z
    let t := radicalHom hε (ofAdd (difference (v*B) N.1 g.1))
    t⁻¹ * g * t = g * N :=
  conjugate_on_image_fiber hε (v*B) g Z (isIdempotentElem_aeval_of_charpoly_eq bez hg) hf

/-- Continuity needs no equation on g. This version accepts any continuously varying matrix. -/
theorem continuous_difference [TopologicalSpace k] [IsTopologicalRing k]
    {Y : Type*} [TopologicalSpace Y] {g : Y → Matrix n n k} (hg : Continuous g)
    (p : k[X]) (u : Matrix n n k) : Continuous (fun y ↦ difference p u (g y)) := by
  have pe : Continuous (fun a : Matrix n n k ↦ aeval a p) := by
    induction p using recOnHorner with
    | M0 => simpa using (continuous_const (X := Matrix n n k) (y := (0 : Matrix n n k)))
    | MC p a _ _ ih => simpa [Pi.add_def] using ih.add (continuous_const (y := algebraMap k (Matrix n n k) a))
    | MX p _ ih => simpa [Pi.mul_def, id_def] using ih.mul (continuous_id (X := Matrix n n k))
  exact (pe.comp (hg.mul continuous_const)).sub (pe.comp hg)

#print axioms conjugate_on_image_fiber
#print axioms conjugate_on_primary_fiber
#print axioms continuous_difference
end New.ProjectorAdapter
