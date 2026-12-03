# Exact determinant expectations under nearly maximal limited independence

Research note, 2 December 2026. The paper generalizes the ProveIt rank-two expected-determinant threshold to fixed rank-one updates under limited independence. It uses the catalogued sparse-support permanent circuit lower bound (assumed as requested).

## Main results

- Dimension N: N-wise independence suffices for the rank-one expectation identity, and N-1 does not.
- For any bipartite graph of maximum degree three and n vertices per side, r >= 2, dimension N=rn and k=r-1, the construction has exactly three equal-amplitude rank-one update signs per diagonal coordinate. The distribution of every subset of at most k coordinates is identical to the independent reference law, independent of the inputs. The exact determinant expectation is the matching partition polynomial with activities alpha^r p_e.
- Conditional on the catalogued sparse-support permanent bound, exact rational or division-free circuit complexity is exp(Omega((log n)^2/(log log n)^2)). Choosing r=n^ceil(log log n) yields k=N^(1-o(1)) and exp(Omega((log N)^2/(log log N)^4)) complexity. This notation is logarithmic, not k/N -> 1.
- The constant answer 1 has relative error at most 3n alpha^r. A higher-precision deletion approximation and exact reference DP are described.
- Unconditional single-call #P-hardness for rational evaluation at fixed alpha=1/12, p_e in {0,1/2}, full-support laws and a fixed subcubic graph per input size. A radix decoder recovers the binary permanent.

## Files

- `paper.tex`, `paper.pdf`: complete proofs, source citations, comparison and further research questions.
- `verify.py`, `verification.json`: exact standard-library finite regression tests, including parity marginals, full outcome enumeration of small principal minors, padded coordinate distributions, split gadget and radix decoding, and approximation bounds.
- `SOURCES.md`: repository provenance and novelty scope.
- `Makefile`, `SHA256SUMS`: reproducibility and integrity.

Run `python3 verify.py` or `make check` (Python 3.10+), and `make pdf` (pdfLaTeX with standard AMS, Latin Modern, microtype, hyperref packages). Run `sha256sum -c SHA256SUMS` before making modifications. The finite tests do not verify the assumed theorem or constitute a formal proof; no independent Lean formalization or publication priority is claimed.
