# Hidden global complexity under exact local independence

Research derivation for ProveIt, 2026-12-03.

## Main results

For a predetermined L-by-L square torus (L >= 5), N=L^2 and Q=16N, each vertex uses one common symmetric centered four-leg rule S, with |S| <= eta < 1. Independent uniform edge labels and private coins generate signs Y. The exact law is

    Pr(Y=y) = 2^(-N) (1 + K(S) product_v y_v),
    K(S) = Q^(-2N) sum_{edge labels a} product_v S(a at v).

All proper marginals are uniform and total variation distance is |K|/2 <= eta^N/2 (sharp). An explicit complex affine specialization satisfies

    K(Phi(X)) = Q^(-2N) * (8N) * 4^(2N) * Per_(L-2)(X).

Consequences:

- Assuming the claimed OpenAI family 379.3 permanent bound, exact and ordinary border circuit size is exp(Omega((log N)^2/(log log N)^2)). Exact lower bounds persist on every nonempty relative open promise set, including division and finite bounded comparison control.
- An alternative, weaker transfer uses only OpenAI family 379.2: N^Omega((log N)^(1/12)), with alphabet Q'=8(L-2)L^2.
- VNP-completeness under affine substitutions and nonzero scalar rescaling; no strict variable-or-constant p-projection claim.
- Unconditionally, one exact real rational likelihood query recovers a binary permanent with polynomial bit overhead. The local rule is efficiently exactly sampleable, and ordinary likelihoods admit a deterministic relative FPTAS for fixed eta.

## Files

- `paper.tex`, `paper.pdf`: ten-page mathematical paper, with full proofs, assumptions and scope.
- `verify.py`, `verification.json`: reproducible exact finite checks using Gaussian integer pairs and rational arithmetic. The full tagged torus contraction is not enumerated; checks verify the small homogeneous graph contractions, degree-four coordinates, true torus exterior pins and sampled tag entries, grid/permanent identities, signed radix decoding, every proper marginal on a small periodic multigraph, and its transfer-matrix calculation.
- `SOURCES.md`: consulted source paths, blob IDs and dependency ledger.
- `Makefile`: compile the paper and reproduce the checks.
- `SHA256SUMS`: hashes of the deliverables, excluding the checksum file itself.

## Reproduce

    make verify
    make paper.pdf
    sha256sum -c SHA256SUMS  # before rebuilding files

No third-party Python modules are required. The paper requires pdfLaTeX with AMS, Latin Modern, microtype, geometry and hyperref packages. Exact checks are finite sanity checks; they do not prove the general theorem or validate the imported lower bound. The explicit dense input can be very large (Q^4 scalar entries), despite polynomial asymptotic size. The theorem concerns characteristic zero and a growing edge alphabet. No Lean/Rocq proof, comprehensive priority search, or independent replay of the claimed source proof is supplied.
