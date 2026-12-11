import EnclosingTetrahedron

/-!
# Assumption Audit for `EnclosingTetrahedron`

Prints the axiom dependencies of the main public theorems. Only the standard Lean axioms
`[propext, Classical.choice, Quot.sound]` should appear.
-/

#print axioms EnclosingTetrahedron.enclosing_tetrahedron_bound
#print axioms EnclosingTetrahedron.unitCube_minEnclosingVol
