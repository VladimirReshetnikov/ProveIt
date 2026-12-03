# Perfect centerless groups with programmable characteristic complexity gaps

Research note, December 2, 2026. The theorem is derived under the user's instruction to accept the catalogued mathematical claims. No GitHub files were modified.

## Main result

For every prime p >= 7 and integer t >= 1, there are explicitly presented perfect centerless groups G(t,d) of order N = 60 p^(8t+9), 1 <= d <= t, having quotient A5 and a normal class-two exponent-p subgroup P with derived subgroup of order p^9. For convolution, ordinary/asymptotic multiplication tensor rank, one cubic convolution coefficient, squaring, fixed powers prime to p, and generic rational inversion, the modular arithmetic complexity is between Omega(N) and N poly(t). In any other field characteristic, the bounds are Omega(N p^d) and O_epsilon(N^(1+epsilon) p^d). Thus every exponent 1 + theta/8 for theta in [0,1] is realized outside characteristic p, with exponent 1 inside characteristic p, at the same group orders.

The new construction uses the four-dimensional deleted permutation module of A5 and the nine-dimensional traceless self-adjoint endomorphism module. The inverse lower bound uses extraction of the mixed second-order jet at a generic point and the asymptotic sum law for independent matrix products. In particular it covers coefficient characteristics 2, 3 and 5, where the full group algebra need not be semisimple.

## Contents and reproducibility

- `paper.tex`: full mathematical proof, precise formal arithmetic model and novelty/dependency audit.
- `paper.pdf`: compiled 9-page manuscript, rendered and visually inspected.
- `verify.py`: standard-library-only finite-field checks of the new construction and algebraic extraction identities.
- `verification.txt`: actual output of `python3 verify.py`.
- `sources.json`: GitHub source paths, blob IDs where available, and dependency/novelty ledger.
- `Makefile`: reproduce checks and PDF compilation.

Run `make check` and `make pdf`. Finite checks do not prove any asymptotic statement or replay Lean. The lower bounds are conditional on the stipulated source results, in particular the equality omega = 9/4 (not just its upper bound). The nonmodular complexity model is nonuniform formal arithmetic, not uniform bit complexity. Inverse circuits compute the generic rational map; the characteristic-p algorithm also handles every unit by pivoting in the fixed quotient algebra. The result is a candidate new extension, not an independently certified breakthrough or an exhaustive priority claim.
