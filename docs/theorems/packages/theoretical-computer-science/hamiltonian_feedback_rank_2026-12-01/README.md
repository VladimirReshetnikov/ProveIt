# Exact Hamiltonian-cycle sums with a low-rank part and few feedback edges

Prepared for Vladimir Reshetnikov, 1 December 2026.

## Main result

For an explicitly supplied rational decomposition

\[
A=S+UV^{\mathsf T},\qquad U,V\in\mathbb Q^{n\times r},
\]

form the **simple undirected off-diagonal support** of `S`: there is one edge `{i,j}` when `i != j` and either `S[i,j]` or `S[j,i]` is nonzero. Opposite directed entries share the same support edge. Let

\[
\beta=|E|-n+c,
\qquad D(n,r)=\binom{n+r}{r},
\qquad f(t)=\frac{t}{\sqrt{\log_2(t+2)}}.
\]

Here `c` includes isolated components. The input explicitly represents all vertices, so its bit length `L` is at least `n`. Rank width can be reduced to at most `n` by rational linear algebra.

**Accelerated theorem, accepting the specified source clique-contraction theorem:** the exact directed Hamiltonian-cycle sum is computable deterministically in

\[
(L+1)^{O(1)}2^{O(f(\beta))}D(n,r)^{O(1)}.
\]

**Unconditional theorem:** the same structural reduction, evaluated by exhaustive kernel enumeration, gives

\[
(L+1)^{O(1)}2^{O(\beta)}D(n,r)^{O(1)}.
\]

Thus arbitrary signed rational forest corrections and fixed rank have unconditional polynomial complexity. Under the accepted source theorem, fixed rank and `beta = O(log n sqrt(log log n))` also suffice for polynomial time. The rank cost for `1 <= r <= n` is `2^{O(r log(2+n/r))}`.

All weighted Hamiltonian-path sums and all edge participation weights have the same exponential factor, with polynomial additional work.

## What this adds

The prior ProveIt package `sparse_lowrank_hamiltonian` uses the number `m` of sparse nonzero entries in place of `beta`. Its first research question explicitly asks whether a cycle-rank or feedback-edge parameter can replace `m` while retaining the rank term. This paper supplies that reduction, including the complication caused by the artificial blue arcs of its determinant expansion.

Trees and long corridors are compressed to finite boundary routing tables. These keep blue return paths through the same boundary bond, including simultaneous returns at both ends. Closed blue cycles receive exactly one minus sign. The remaining sign is expressed by a permutation of selected boundary darts and a groupwise block-transpose identity. All one-boundary pendant pieces are absorbed before the `O(beta+r)` kernel-size bound is used.

This is a new-to-the-inspected-catalog result with a complete mathematical proof. The archive does not certify worldwide priority, claim human peer review, or provide a machine-checked Lean proof. The fast exponent uses exactly the accepted input stated in Section 2 of the paper. The unconditional structural theorem does not use that input.

## Contents

| File | Purpose |
|---|---|
| `main.pdf` | Complete research paper: statements, proofs, bit-complexity audit, corollaries, references, and proof-status ledger |
| `main.tex` | Editable LaTeX source |
| `PROOF_REVIEW.md` | Independent parallel mathematical review, resolved edge cases, and scope of the exact checks |
| `FORMALIZATION.md` | Formalization roadmap; no unchecked Lean file is presented as a proof |
| `SOURCE_MANIFEST.json` | Pinned repository snapshot, source paths, blob IDs where available, and external references |
| `NOVELTY_AUDIT.md` | Comparison with the inspected corpus and selected primary literature |
| `reproducibility/verify.py` | Exact small-instance reference verifier using Python's standard library |
| `reproducibility/verification_results.json` | Machine-readable recorded verification run |
| `reproducibility/verification_results.txt` | Human-readable verification summary |
| `reproducibility/create_figure.py` | Recreates the exact corridor-routing schematic; requires Matplotlib |
| `reproducibility/build.sh` | Runs the reference checks and rebuilds the paper |
| `figures/routing_kernel.pdf`, `.png` | Vector and raster versions of the proof schematic |
| `SHA256SUMS.txt` | Checksums for the delivered files, excluding this checksum file itself |

## Verification results

All **286 exact cases** passed:

- 48 algebra cases comparing direct Hamiltonian sums, the signed filter, rank truncation, and factorial completion;
- 185 full colored-sum versus routing-kernel comparisons;
- 1 forced two-return corridor signature;
- 40 dart-permutation and local block-sign cases;
- 12 edge perturbation and Hamiltonian-path cases.

The kernel comparisons include every loopless directed support on three vertices, each with and without a prescribed artificial arc. They also include signed rational weights, reciprocal arcs, isolated and protected roots, unrooted cycles, artificial parallel arcs and loops, empty sparse support, zero rank, and the one-vertex convention.

**Implementation boundary:** `verify.py` deliberately enumerates small piece interiors and kernels. It checks the mathematical identities, including the new routing mechanism. It does not implement the polynomial tree-DP kernel builder or the imported fast clique solver, and its execution time is not a benchmark for the theorem. The asymptotic running time follows from the paper's proof.

## Reproduce

With Python 3.10 or later:

```sh
python3 reproducibility/verify.py
```

The verifier regenerates its JSON and text output next to the script. No Python packages are needed.

To rebuild the PDF, use a normal TeX installation providing pdfLaTeX, Latin Modern, AMS packages, `microtype`, `geometry`, `mathtools`, `booktabs`, `longtable`, `graphicx`, `xcolor`, `xurl`, `hyperref`, and `enumitem`:

```sh
sh reproducibility/build.sh
```

The supplied figure is sufficient for compilation. To recreate it, install Matplotlib and run:

```sh
python3 reproducibility/create_figure.py
```

## Source snapshot

The ProveIt repository was read at commit:

`fb9efe1678db6a9ceede3563b54f7865100fa959`

Primary source paper:

https://github.com/VladimirReshetnikov/ProveIt/blob/fb9efe1678db6a9ceede3563b54f7865100fa959/docs/theorems/packages/sparse_lowrank_hamiltonian/main.tex

The `web` subdirectory was examined, including the Anthropic counting and fine-grained algorithm statements and the OpenAI algorithmic index. The complete manifest records the sources used. Repository files were read; this delivery does not make a repository commit.
