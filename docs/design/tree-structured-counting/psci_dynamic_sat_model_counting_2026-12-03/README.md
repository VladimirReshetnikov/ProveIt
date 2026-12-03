# Persistent Separator-Contraction Indexes (PSCI)

Research note, December 3, 2026. Start with `paper.pdf` (13 pages).

## Results

For a fixed tree of overlapping variable bags, let `m` be the number of bags,
`B` the maximum bag size, `s` the maximum edge separator size, and `a` the
maximum union of separators at a bag. Clause width `k` is fixed in the main
regime. The running-intersection condition must hold. Updates set membership
of one clause at a specified bag, in any prior version.

* **SAT:** conditional on catalogued Anthropic AF-E01, deterministic worst-case
  `2^{o(B)} log(m+1)` update time for fixed `k,s`, constant-time SAT and fork
  operations, and polynomial retained storage per bag, even if `a=B`.
* **Modulo counting:** same qualitative bounds for a fixed modulus when the
  number of distinct nonempty light-child separator scopes per bag is linear
  in its size (automatic for `s<=1`). The proof works also for composite moduli.
* **Exact counting:** with small total interface, only the edited bag's local
  count table needs solving. The other updates are table and matrix contractions.
  OpenAI family 107.1 improves the optional dense matrix backend's exponent
  to `9/4+epsilon`; a finite algebraic-coefficient lift supplies a bit bound.
  Exact-count queries return a handle; output can require `n+1` bits.
* **Persistence:** a fixed weighted heavy-path expression tree has logarithmic
  depth; an update path-copies only one root-to-leaf path. All versions survive.

For `B = ceil(log_2(m+2) (log_2 log_2(m+4))^{1/4})` and fixed `k,s`, the SAT
and appropriately scoped residue modes have near-linear preprocessing,
subpolynomial worst-case edits, and constant-time queries. The explicit
assignment-table baseline enumerates `2^B`, superpolynomial in this regime.
This is a comparison against explicit-table DP, not a universal optimality or
priority claim. No change to the GitHub repository was made.

## Files and reproduction

- `paper.tex`, `paper.pdf`: theorem statements, proofs, algorithms, discrete
  and arithmetic resource bounds, comparison, limitations and references.
- `reference.py`: exact reference implementation of all three variants with
  immutable versions and a weighted heavy-path layout.
- `verify.py`, `verification.txt`: deterministic verification and recorded
  run, including exhaustive small model counts, gadget multiplicities,
  branching histories, object sharing, and layout tests through 8,191 bags.
- `SOURCES.md`: source provenance and prior-work audit.
- `Makefile`, `SHA256SUMS`: build and integrity instructions.

Run with Python 3.10+ (standard library only) and a standard TeX installation:

```sh
sha256sum -c SHA256SUMS
python3 verify.py
make pdf
```

The reference solver enumerates assignments and uses ordinary matrix
multiplication, not AF-E01 or the fast matrix backend. The verification
checks the reductions and persistence invariants, not asymptotic performance.
The written proofs are conditional on the supplied premises and have not
been independently refereed or Lean-formalized.
