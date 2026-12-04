# PanelPatch exact reference

Python 3.10 or newer; no third-party packages are required.

```sh
python3 verify.py
```

The script writes `verification.json` and `verification.txt`. It checks exact
answers over GF(2), GF(3), and GF(101), branching persistence, all-rank sparse
patch certificates, the adjugate and determinant derivatives, and local
support sandboxes against independent dense calculations.

## Minimal example

```python
from panelpatch import PanelPatch, SupportSandbox

index = PanelPatch([[1, 0], [0, 1]], p=101, b=1, B=2)
v = index.update(0, 0, 1, 3)
assert index.panel(v, [0, 1], [0, 1]) == [[1, 98], [0, 1]]
assert index.panel(0, [0, 1], [0, 1]) == [[1, 0], [0, 1]]

# A simultaneous patch may be nonsingular even when every scalar ordering
# encounters a singular intermediate matrix. No outer version is created.
edits = [(0, 0, -1), (1, 1, -1), (0, 1, 1), (1, 0, 1)]
answer = index.patch(0, edits, rows=[0, 1], cols=[0, 1])
assert answer.determinant == 100
assert answer.rank == 2
assert answer.inverse_panel == [[0, 1], [1, 0]]

# Local experiments share a single extracted inverse core.
local = SupportSandbox.from_index(index, 0, patch_rows=[0, 1], b=1, B=2)
w = local.update(0, 0, 0, 2)
assert local.determinant(w) == 3
assert local.response(w) == [[34, 0], [0, 1]]
```

## API and guarantees

- `PanelPatch.panel(version, rows, cols)` returns an exact inverse submatrix.
  Order and repeated indices are preserved. Empty row or column lists work.
- `PanelPatch.patch(version, edits, rows=(), cols=())` treats the listed
  `(row, column, increment)` edits simultaneously. It returns determinant,
  rank, the small update kernel and adjugate, the determinant derivative
  with respect to every listed coefficient, all leave-one-out determinants,
  and an inverse panel if the final matrix is nonsingular. Zero increments
  and repeated coordinates retain their separate derivative slots.
- `SupportSandbox.from_index(index, version, patch_rows, patch_cols=None)`
  freezes the core `G = inverse[patch_cols, patch_rows]`. The two support
  lists must have the same length; omitted `patch_cols` means identical
  supports, which is the principal-support case stated in the paper.
  Its versions represent arbitrary coefficient matrices `Delta`
  in `A + E_patch_rows Delta E_patch_cols^T`. `response` returns the changed
  inverse on the corresponding core. Singular `G` is supported.
- `SupportSandbox.update` creates a persistent local child when the final
  augmented matrix is nonsingular, and otherwise raises `ValueError`.
- `SupportSandbox.entry(version, i, j)` reads one entry of the ambient
  inverse response. `response` reads a chosen block (the full core by default).
- `SupportSandbox.patch` returns an **ambient** hypothetical certificate:
  determinant, rank, gradients, and leave-one-out values refer to the
  original ambient matrix, while edit indices and derivative slots refer
  to the local coefficients of `Delta`. Its inverse panel is the updated
  core response. The ambient rank is `ambient_n - lifted_n + rank(M)`;
  determinant-related values include the frozen outer determinant factor.
- `SupportSandbox.patch_lift` exposes the corresponding certificate for
  `M = [[I,-G],[Delta,I]]` itself, with translated lifted edit coordinates.
- `SupportSandbox.subsandbox(version, support)` opens a smaller independent
  sandbox from a chosen local historical state. It preserves the frozen
  original ambient dimension and uses the current ambient determinant.

`from_index` and `subsandbox` set the ambient metadata automatically. The
low-level constructor from a core matrix alone accepts optional certified
`base_determinant` and `ambient_n` metadata. Without an ambient dimension,
it uses its block lift as the ambient system; for a core taken from another
matrix, use `from_index` or supply that matrix's dimension explicitly.

The underlying BranchWood updates preserve only nonsingular stored
matrices. Hypothetical patch certificates permit singular final matrices.
Every arithmetic input is reduced modulo the supplied prime. Primality is
the caller's responsibility; this is a reference over fields, not over
arbitrary residue rings. Invalid indices raise `IndexError`.

## What the implementation validates

The panel algorithm uses exactly the required selected checkpoint blocks:
`R x C`, `R x I`, and `J x C`, followed by the already-stored LDU solve.
It does not materialize the full inverse, gather all ambient rows, issue
one scalar inverse query per output, or rebuild the internal `J x I`
checkpoint block. The test suite temporarily disables the forbidden
backend calls and records all multiplication shapes.

All numerical kernels here are classical. The LDU solve uses several
right-hand sides and costs `O(h^2 k)` for descriptor length `h` and `k`
output columns. Adjugates use elimination plus a corank-one formula, rather
than computing all cofactors independently. The asymptotic exponent claims
in the paper use the stated fast-kernel hypotheses; this executable does
not implement or benchmark those kernels. The tests establish finite
instance algebra and invariants, not a machine-checked proof of the paper.

The imported backend also uses elementary ancestor walks and classical
rebuilding. See `UPSTREAM.md` for attribution.
