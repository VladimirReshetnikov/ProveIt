import EnclosingTetrahedron.Certificates
import EnclosingTetrahedron.FourierMotzkin
import EnclosingTetrahedron.PolytopeVolume
import EnclosingTetrahedron.MixedVolume
import EnclosingTetrahedron.Normalization
import EnclosingTetrahedron.DirectionalBounds
import EnclosingTetrahedron.TemplateAndMain

/-!
# EnclosingTetrahedron — Universal Tetrahedral Enclosure Bound in ℝ³

Facade module importing the full self-contained formalization of
`Geometry/EnclosingTetrahedron/docs/report.tex`:

- `EnclosingTetrahedron.enclosing_tetrahedron_bound`:
  For every compact convex body `K ⊆ ℝ³` with nonempty interior,
  `0 < minEnclosingVol K` and `minEnclosingVol K < (27000 / 3071) * (volume K).toReal`.
- `EnclosingTetrahedron.unitCube_minEnclosingVol`:
  For the unit cube `[0, 1]³`, `minEnclosingVol unitCube01 = 9 / 2`.
-/
