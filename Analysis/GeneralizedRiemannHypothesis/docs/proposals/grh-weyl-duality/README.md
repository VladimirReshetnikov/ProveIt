# One block determinant for integral Weyl duality

**Read `weyl-duality.pdf` first.** The six-page paper derives a replacement for the construction of `New.exists_isDualIsometry` in the readable Dirichlet GRH proof. The source is `weyl-duality.tex`.

A single block determinant produces the integral rows of the duality map and the identity of its Gram forms. The main source target spans 223 physical lines. The implementation work still needed to connect the lemmas to the repository's tableau and polynomial types is described on page 6. Source comparisons use ProveIt commit `9f4baafefb9e7b63eddc520f55747daf0ed20623`. The target block and proposal corpus also match `5c2a860e8c92b7227b33e3d43e099fef1e04847c`.

## Contents

| Path | Contents |
|---|---|
| `weyl-duality.tex`, `weyl-duality.pdf` | Derivation, exact signs, source links, scope and port instructions. |
| `lean/` | Six independent Mathlib modules with 16 theorem declarations and their axiom queries. |
| `checks/replay_lean.py` | Compiles and kernel-replays every supplied Lean module in a temporary directory. |
| `checks/check_flag_duality.py` | Exact-arithmetic tests of flags, triangular weights, Gram matrices, inverse signs and a two-place product. |
| `checks/audit_duality.py` | Source ranges, exact identifier uses, import paths and proposal inventory for a local checkout. |
| `evidence/lean-replay.txt` | Lean version, Mathlib revision, hashes of verified Lean files, axiom reports and kernel replay results. |
| `evidence/exact-checks.txt` | Expected deterministic output of the arithmetic checks. |
| `evidence/proposal-comparison.md` | Comparison with the 13 proposal folders, the upstream compact proof and historical antecedents. |
| `evidence/source-audit.json` | Reproducible source inventory at the analysis pin. |
| `SHA256SUMS` | SHA-256 hashes for all other archive members. |

## Reproduction

To rebuild the paper, run twice in the extracted directory.

```sh
pdflatex -halt-on-error weyl-duality.tex
pdflatex -halt-on-error weyl-duality.tex
```

The arithmetic checks used Python 3 and SymPy 1.14.0. The source audit requires Python 3.9+ and a checkout of ProveIt at the analysis pin.

```sh
python3 checks/check_flag_duality.py
python3 checks/audit_duality.py /path/to/ProveIt
sha256sum -c SHA256SUMS
```

For the Lean checks, use Lean 4.35.0 with Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. From a Lake project with those dependencies built, run the following command, substituting the absolute path to this extracted package. The ProveIt project at `Analysis/GeneralizedRiemannHypothesis/Lean/grh` pins those versions.

```sh
lake env python3 /path/to/extracted-package/checks/replay_lean.py
```

The replay covers the 16 standalone theorems. The matrix assembly in ProveIt's types, its downstream build and the resulting net line change are open parts of the port. The evidence files record the checks carried out for this proposal.
