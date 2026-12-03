# The minimum spectral prices of hypergraph shares

`paper.pdf` is the complete 14-page manuscript; `paper.tex` is its editable
LaTeX source. All stated algebraic results hold over every field, including
finite fields. The physical GHZ interpretation applies over the complex
numbers in the exact stochastic local-map model.

The main theorem identifies the full coordinatewise minimal boundary of
simultaneous hyperedge prices in the global tensor spectrum. It also gives an
exact formula and a certified minimum-cut algorithm for the asymptotic
subrank of any fully tagged finite library of hypergraph GHZ networks.

For the direct sum of the `q`-level shares on every `r`-subset of `k` parties,
the asymptotic subrank is `binom(k,r) q^(r/k)`. For `2 <= r < k`, its exact
catalytic subrank at power `s` is `ceil((binom(k,r) q^(r/k))^s)-1`.
The integer endpoint is excluded even when the exponential rate is an integer.

For example, the direct sum of the six pairwise 4-level shares on four parties
has subrank 6, second-power subrank 36, third-power subrank 504, asymptotic
subrank 12, and catalytic subrank 11.

## Files

- `paper.tex`, `paper.pdf`: complete statements, proofs, source boundary,
  comparison with prior work, and bibliography.
- `code/verify.py`: Python standard-library finite checks and reference
  conditional-gradient implementation.
- `data/verification.json`: recorded result of 341 passing checks.
- `data/build_validation.json`: compilation and review status.
- `notes/proof_and_novelty.md`: precise dependencies, critical proof points,
  prior overlap, and novelty limits.
- `notes/sources.json`: pinned repository paths, hashes, and external sources.
- `notes/formalization_plan.md`: proposed formalization modules; not a Lean
  certificate or an asserted completed formal proof.

## Reproduction

From this directory:

```bash
python3 code/verify.py
latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex
```

The first command needs only Python 3. The second needs a normal TeX Live
installation with the standard packages named in the source. No downloaded
image, bibliography database, or external data file is required.

## Scope

The source collection motivates the problem. The proof imports classical
integer orthogonal representations, diagonal partition rank, and Strassen
duality. The extension of the hypergraph minimum-cut result to arbitrary fields
is proved explicitly by formal coefficient extraction, without interpolation
over the field. No recent RH, GRH, or matrix-multiplication claim is an input.

The complex laminar spectral-price construction has antecedents in recent
noncrossing quantum functionals, explicitly discussed in the paper. This is a
proposed combined research extension with bounded novelty review, not a claim
of established historical priority or external peer review. The code validates
finite identities and numerical certificates; it does not machine-check the
general tensor theorems or implement a physically efficient protocol.
