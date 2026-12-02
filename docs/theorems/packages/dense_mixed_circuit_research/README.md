# Exact counting and superlinear lower bounds for dense mixed-basis Boolean circuits

Research derivation, 1 December 2026.

**Start with `main.pdf`.** The manuscript proves the following consequences relative to the uniform exact CNF-counting theorem AF-E01 (Anthropic, as recorded in ProveIt's `docs/theorems/web` catalog):

- A uniform exact counting algorithm for arbitrary-depth circuits with explicitly listed bounded-width DNF/CNF gates and dense weighted modular gates. It is charged by input-plus-gate count, maximum width, common modulus, and exceptional-gate count, not by the number of wires or terms in the exponential parameter. A polynomial factor in the full input length remains.
- A single language in E^NP that, at infinitely many lengths, has no circuits meeting the simultaneous gate/width/modulus budget (Theorem 1.4). For fixed width and modulus, this implies a gate lower bound of order n sqrt(log n)/log log n with a sufficiently small linear number of weighted modular gates permitted. The width may also grow polylogarithmically as specified in Corollary 1.5.
- A structural counting separation showing that even width-2 DNF gates can compress a linear number of unbounded AND/OR/binary gates into one gate.
- Subexponential exact prime-implicant size distributions for general CNFs in the combined variable-and-clause parameter, and exact inclusion-minimal transversal, dominating-set and total-dominating-set distributions. Dense graphs are allowed.

The new counting interface uses signed cancellation with one selector per DNF/CNF gate and integer Ramanujan-sum filtering with one modular accumulator per Fourier branch. It works over composite moduli as well as primes. The base signed-selector technique has prior art, as documented in the paper.

## Contents

| File | Purpose |
|---|---|
| `main.tex` | Complete LaTeX manuscript, proofs, assumptions, comparison, research questions and bibliography |
| `main.pdf` | Compiled 10-page manuscript |
| `verify.py` | Python standard-library exact reference compiler and finite tests |
| `verification.txt` | Actual output of the executed checks |
| `sources.md` | Source inspection, pinned catalog/source identifiers, and overlap/novelty limits |
| `build.sh` | Rebuild the PDF and run the tests |
| `SHA256SUMS` | Integrity hashes of the packaged files |

## Reproduction

Use Python 3.10+ and a standard TeX Live installation (AMS math, geometry, mathtools, booktabs, microtype, enumitem, hyperref).

```sh
sha256sum -c SHA256SUMS
python3 verify.py
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
```

The test backend deliberately enumerates small original-wire/selector assignments, then propagates unique Tseitin auxiliary variables. It validates the integer orthogonality identity, modular accumulator truth conditions, full mixed-circuit signed count, and prime-implicant size profiles. It does not implement or empirically benchmark the imported subexponential counting algorithm, and it is not a formal proof of asymptotic bounds.

## Proof and novelty status

All claims in the manuscript are conditional on the precise upstream counting assumptions where stated. We did not independently check their Lean proofs or machine-formalize the new derivations. A targeted comparison identified existing extended-basis lower bounds (Wu–Wang, November 2026) and earlier long-clause signed selectors, so neither is claimed as new in isolation. The extension is the simultaneous mixed rich-gate basis and its uniform joint budget, plus the additional counting applications. The targeted screen cannot certify worldwide priority or field-level breakthrough status. The lower bound is infinitely often, superlinear (not superpolynomial), for E^NP, with an explicit nonstandard gate-count measure and a restricted exceptional budget. It does not settle P versus NP.
