# Block-local subexponential Hamiltonian counting

Research package, 2026-12-02. Main paper: `paper.tex` and `paper.pdf`.

## Result

For A = S + UV^T with rational input of binary length L, width r, and b equal to the maximum feedback-edge number of any biconnected block of the undirected off-diagonal support of S, exact directed weighted Hamiltonian-cycle counting has bit time

    poly(L) * binom(n+r,r)^O(1) * 2^O(b/sqrt(log2(b+2)))

under the uniform clique-contraction premise stated in the prior ProveIt Hamiltonian-feedback-rank package. Without the premise the exponential factor is 2^O(b). The previous Hamiltonian-feedback-rank bound uses the total feedback-edge number beta rather than b. This note does not solve the entire cycle-profile problem.

The original contributions are the omitted-generator reduction, the fixed-parity exterior message law, and its grouped signed block contraction. Weighted paths, exact participation, and exact sampling also follow.

## Reproduction

- Compile the paper: `make paper.pdf` (pdfLaTeX and standard AMS packages).
- Run the finite checks: `python -m pip install -r requirements.txt` then `python verify.py`.
- The recorded output is `verification.json` (2,168 passed checks).
- `SOURCES.md` gives the inspected repository sources and precise blob IDs.
- `PROOF_REVIEW.md` identifies the key correctness issues and the limits of verification.

The verifier is deliberately small-instance code. It evaluates block-cut messages and eliminates degree-two interiors first, then uses exhaustive signed joins for the rest; it implements simplex interpolation and independently enumerates full Hamiltonian permutations. It does not implement the conditional fast clique backend or certify its running time empirically. The new proof is human-readable, not Lean-formalized. No global priority or optimality assertion is made. No repository files have been modified.
