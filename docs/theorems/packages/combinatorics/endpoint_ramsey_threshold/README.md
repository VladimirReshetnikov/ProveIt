# A sharp threshold for endpoint arithmetic Ramsey obstructions

Research note dated 2 December 2026, prepared for ProveIt.

## Result

For fixed k,s >= 3, let G_k(A) join the endpoints of every k-term progression contained in A. The threshold scale for a random subset R=[N]_p to retain a positive fraction with K_s-free endpoint graph is

    q_N = N^(-2/(2+s(k-2))).

- If p/q_N -> 0 and pN -> infinity, almost all of R can be retained with K_s-free endpoint graph. All progressions in the retained set are blocked by endpoint edges.
- If p/q_N -> infinity, the largest such subset has relative size tending to zero in probability. This qualitative assertion uses classical Szemeredi and containers.
- Under the printed quantitative progression estimate of OpenAI family 159, the upper statement has an explicit stretched-logarithmic density cutoff and a sparse witness supersaturation bound.
- Combining with ProveIt's fixed-graph result yields a fixed/adaptive separation for 2/(2+s(k-2)) < theta < 1/(k-1) when p=N^(-theta), and a weighted infinite counterpart.

The two geometric ingredients are a collision bound using triangulations and a strict rank-density balance for all subsets of a simplex-edge coefficient system. The paper includes the proofs and a dependency/limitations section. The upper threshold applies only to the endpoint rule; arbitrary adaptive choices of blocking pair remain open. The critical constant regime is not settled. Novelty is a candidate claim, not a certified priority claim. No Lean proof is supplied.

## Files

- `paper.tex`, `paper.pdf`: complete research note and compiled PDF.
- `verify.py`, `verification.txt`: deterministic integer-arithmetic checks and their output.
- `sources.md`: inspected repository materials, exact blob identifiers, and dependencies.
- `Makefile`: rebuild PDF and run the checks.
- `SHA256SUMS`: integrity hashes for the included payload files.

## Reproduction

From this directory run `make` (requires a standard pdfLaTeX installation and Python 3.8+). The checks exhaustively enumerate subsets of selected coefficient configurations, integral core tuples over small intervals, and the deletion rule on all subsets of a 12-element interval. They do not verify the external theorems or prove the asymptotic result.
