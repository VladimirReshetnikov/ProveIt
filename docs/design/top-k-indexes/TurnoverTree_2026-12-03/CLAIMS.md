# Claim and implementation map

Let `H(x) = x log(1+n/x)` and let c count exchanged members, so the explicit delta contains 2c IDs.

| Result | Evidence | Delivered implementation |
|---|---|---|
| Persistent interval affine action plus repair in `O(log(n+1)+H(c+1))` worst-case time | Complete reduction and proof in paper, using published linear binary-heap selection | Strongest time backend not implemented |
| Simple interval action plus repair in `O((c+1)log(n+1))` | Exchange lemma and path copying | `backend="swap"`, fully implemented |
| Batch action plus repair with `O(log(n+1)+H(c+1))` node/projection allocation | Scaffold-union proof | `backend="batch"`, fully implemented |
| Executable batch time `O(log(n+1)+H(c+1)log(H(c+1)+1))` | Ordinary-heap selection analysis | `backend="batch"`; no hidden linear-selector claim |
| O(1) fork and whole-universe positive affine action | Immutable root and tag composition | Implemented and tested |
| O(k+1) enumeration of selected IDs in key order | Projection has k leaves and k-1 branches | Implemented; score-sorted output not covered |
| Atomic transactions pay for final turnover only | Raw action summaries remain valid for old labels | `actions(...)`, implemented |
| Frozen interval frontier in `O((d+1)log(n+1))` | Complete event formula and persistent sweep proof | `Frontier.build`, implemented with exact rational ties |
| Frontier sample-handle query in `O(log(d+2))` | Binary search on event order | Implemented; full priority version adds `O(log(n+1))` |
| Exact successive PPS subset law | Exponential-race proof for seed-independent weights | Deterministic index supports priorities; no finite-precision exact exponential generator is claimed |
| Minimum expected Hamming coupling for one common cohort multiplier | Monotone within-group prefixes attain every marginal lower bound | Common fixed priorities realize the deterministic coupling |
| Sharp `E[c] <= min(d,k*tanh(abs(log lambda)/4))` | Crossing flux, conditional exponential gaps, Jensen, logistic integration, diffuse-population sharpness | Rational identity checks and exact finite-population calculations accompany proof |

All complexity bounds count exact arithmetic operations, comparisons, and pointer operations. The scalar bit costs of Python integers/Fractions are additional. Node/projection allocation counts in the experiments include temporary records; they are not measurements of the final retained graph's byte size. Tests are finite consistency evidence, not formal proof-assistant certification.

The parameter in the sensitivity cap is `d=min(k,n-k,|I|,|I^c|)`. Do not move d inside the hyperbolic tangent: the paper gives a counterexample to replacing k there by n-k.

The fixed-universe condition, positive slopes, arbitrary-order delta output, seed independence, and absence of a universal data-structure lower bound are substantive parts of the contract.
