# Exact determinant hardness at maximal incomplete independence

Research extension of ProveIt's `limited_independence_determinants` (December 2, 2026).

## Deliverables

- `paper.tex`, `paper.pdf`: complete mathematical exposition and proofs.
- `verify.py`, `verification.json`: exact finite checks of sampler, marginal distributions, weighted permanent identity, fixed subcubic host, precision decoding, and explicit-block enumeration.
- `SOURCES.md`: consulted repository paths and blob IDs, accepted premise, scope.
- `Makefile`: reproduction commands (standard-library Python; pdfLaTeX with AMS and Latin Modern packages).

## Main theorem

For a subcubic bipartite graph G with m edges, choose dimension N≥max(2,m), spectral deviation 0<α<1, and t≥1. A succinct sampler generates N fair signs with every proper marginal jointly uniform and full support, and one fixed rank-one PSD update per diagonal coordinate. The exact expectation is

    E det M = 1 + α^N 2^(-t-m) P_G(p),

where P_G is the edge-weighted perfect matching polynomial. The joint law is within 2^(-t-1) of the independent uniform law in total variation. Set t=N and α=1/4. Accepting web family 379.3 yields superpolynomial exact arithmetic lower bounds at N−1-wise independence; the separate #P-hardness reduction is unconditional and uses a fixed subcubic host and biases in {0,1/2}. The constant estimate 1 is accurate to relative error 2^(-3N), while relative error 2^(-5N-3) suffices to recover a binary permanent in one query.

The input representation differs from the original package: a sampler encodes the parity bias implicitly, not as an explicit independent-block parameter. The paper proves polynomial-time tractability at k≥cN in the explicit independent-block model, for every fixed c>0. This distinction is essential. The imported lower bound, global priority and formal verification are not certified.

## Reproduce

Run `make verify` to rerun exact checks, and `make paper.pdf` to compile the paper twice. No third-party Python dependencies. Finite checks do not establish the general theorem or validate the imported premise.
