# A characteristic-dependent complexity law for nonabelian convolution

Research note, 2 December 2026. Start with **paper.pdf** (12 pages), or read the editable **paper.tex**. All relevant proof steps are supplied in the paper. The recent source claims are treated as premises, as requested.

## Main conclusions

Fix a prime `p` and a finite group `G` with central elementary abelian subgroup `Z = F_p^k`, elementary abelian quotient `V = F_p^d`, and `N = p^(d+k)` group coordinates. Let `M_p(h,D)` count reduced monomials in `h` variables of degree at most `D`, with individual degrees at most `p-1`.

- **Unconditional modular algorithm:** convolution in characteristic `p` costs `O_p(N poly(d+k) M_p(d,(p-1)^2 k))` scalar operations. With a bilinear cocycle the degree bound is `(p-1)k`; if the cocycle depends on just `h` first-operand coordinates, use `h` in place of `d`. The algorithm covers nontrivial lift powers (carry terms). It is uniform given ordered-lift coordinates, and has exponent one when `k=o(d)`.
- **Exact nonmodular law, conditional on the catalogued square matrix-multiplication exponent 9/4 and semisimple asymptotic sum formula:** for each central character `lambda`, let `2 r_lambda` be its alternating commutator rank. The complexity is bounded below by a constant times `S(G) = p^d sum_lambda p^(r_lambda/4)` and above by `O_epsilon(N^epsilon S(G))` for every fixed positive epsilon. The asymptotic multiplication-tensor rank equals `S(G)` exactly.
- **Same groups, different exponents:** extraspecial groups have exponents 1 (modular) versus 9/8 (nonmodular). Every nonmodular exponent in [1, 9/8] can occur while the modular exponent stays 1. Even for a family with center of order `N^(1/65)`, the modular exponent is less than `1+7/65`, whereas the nonmodular exponent is exactly `1+8/65`. All these exponent statements hold for the scalar identity coefficient of a product of three arbitrary input group-algebra elements as well.
- Modular inversion on units has the modular multiplication upper bound times a logarithmic factor. Unit testing reduces to nonzero augmentation.

## Reproduce

Python 3.10+ and the standard library suffice for the checks:

```sh
python3 code/verify.py
```

The script writes `verification/checks.json`. It compares the new modular algorithm with direct group convolution, verifies the nilpotent cocycle coefficients, checks nonmodular block multiplication and isomorphisms, tests inverses, and certifies an entropy-bound inequality using integers. The delivered run passes 30 truncated products, 20 groups, and 20 inverses. The nonmodular checker uses elementary matrix multiplication; it does not implement or verify the imported fast matrix multiplication result.

With a standard TeX Live installation (AMS math, Latin Modern, geometry, microtype, enumitem, booktabs, hyperref, fancyhdr, xcolor), rebuild with:

```sh
make pdf
```

The delivered PDF is compiled from `paper.tex`; the build may differ bytewise on other systems. No internet access is necessary to read the paper or run the checks. Before modifying the files, check integrity with `sha256sum -c SHA256SUMS`.

## Files and provenance

- `paper.tex`, `paper.pdf` — the full proof and typeset manuscript.
- `code/verify.py` — exact reference implementation and test suite.
- `verification/checks.json`, `verification/run.txt` — actual test outputs.
- `verification/proof_audit.md` — proof obligations and boundaries.
- `source_manifest.json` — pinned repository paths and blob hashes, accepted input and novelty screen.
- `Makefile`, `SHA256SUMS` — reproducibility and archive integrity.

Both `docs/theorems` and `docs/theorems/web` were accessed via GitHub at the recorded snapshot. Related packages and literature were screened selectively; the full 307-package collection was not individually read. No repository modifications were made. The new modular algorithm is proved without the new catalogued claims, while the numerical nonmodular lower and upper bounds depend on them. The lower bounds are for formal division-free arithmetic circuits; no matching bit-complexity or finite-field function-circuit lower bound is claimed. The new proofs have not been formalized in Lean or peer reviewed. Worldwide novelty has not been certified; the proposed contribution and existing ingredients are separated in Section 9.
