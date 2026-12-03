# Permutation-induced nonmultiplicativity of asymptotic tensor rank

Research packet, 3 December 2026. Start with **paper.pdf** (compiled mathematical manuscript).

## Main conclusion

Under the stipulated ProveIt inputs, there is a canonical family of binary graph tensors `T_n` with `k_n = 2(136 n + 3 floor(17 n/2))` ordered parties, each padded to local dimension 256. Write `Q_n = 85 n + floor(17 n/2)`. The individual asymptotic rank is exactly `2^(9 Q_n/4)` over every field. Deciding whether `Rtilde(T_n ⊠ pi(T_n)) = Rtilde(T_n)^2` is NP-complete even for permutations `pi` that are fixed-point-free involutions swapping halves. The tensor itself is determined by `n`; only the permutation carries the graph instance.

For `K = 19,268,480,000`, it is NP-hard to distinguish exact multiplicativity from a logarithmic defect at least `2 Q_n/K`, equivalently an exponential loss in the number of parties. Both promise cases have maximum bipartition flattening rank `2^(4 Q_n)` in the product and `2^(2 Q_n)` in each factor. Effective local dimensions in the product on reduction images are at most 1024; the ambient padded product local dimensions are 65,536. The theorem concerns explicit permutation / succinct graph input, not dense coefficient-array input.

## Files

- `paper.tex`, `paper.pdf`: full statement, conditional inputs, construction, proofs, complexity model, examples and references.
- `verify.py`: exact finite checks plus canonical generator of the template, half-swapping permutation, and product graph; Python standard library only.
- `verification.txt`: actual output of the complete verification run.
- `examples/c4_reduction.json` and `examples/k4_reduction.json`: two explicit permutations of the same canonical template (`n=4`), one multiplicative and one strictly nonmultiplicative under the accepted inputs. Edges and indices are zero-based. JSON contains graph descriptions rather than exponentially large coefficient arrays.
- `SOURCES.md`: source identifiers, imported theorem scope, and related-literature comparison.
- `PROOF_AUDIT.md`: proof-critical checks and scope limitations.
- `Makefile`, `SHA256SUMS`: rebuild and integrity checks.

## Reproduction

Verify the original delivered files before rebuilding:

```sh
sha256sum -c SHA256SUMS
python3 verify.py         # includes exhaustive checks on small 3-port toy instances
python3 verify.py --quick # faster check; skips exhaustive toy enumeration
make pdf
```

To construct the reduction for your own simple graph of maximum degree at most 17, prepare a JSON file `graph.json` with `{"n":4,"edges":[[0,1],[1,2],[2,3],[0,3]]}` and run:

```sh
python3 verify.py --input graph.json --output reduction.json
```

The generator computes an exact input coloring deficit by exhaustive enumeration only for n <= 10. It reports conditional tensor-rank bounds, not measured asymptotic ranks. No PCP instance generation, spectral optimization, tensor-rank decomposition algorithm, or Lean proof checker is implemented. The finite tests do not prove the asymptotic statements; the written arguments in `paper.tex` prove the implication from the accepted inputs.

The PDF was built twice with pdfLaTeX and inspected after rasterization. The original repository was not modified. The upstream claims are accepted as the user requested, not independently certified. No exhaustive priority search or independent peer review was performed.
