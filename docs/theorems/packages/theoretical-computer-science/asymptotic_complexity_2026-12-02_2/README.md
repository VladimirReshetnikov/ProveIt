# Sharp amortization constants and certified polynomial-time stochastic games

Research report with full proofs and reproducible checks, 2 December 2026.

Start with **research.pdf**. Its complete source is **research.tex** and the
files in **sections/**. The paper proves new consequences of the supplied
ProveIt results, taking those results as premises as requested.

## Main results

### Exact matrix-batching constants

For a finite batch of matrix-multiplication tensors, let the gain be the sum
of their individual asymptotic ranks divided by the asymptotic rank of
their direct sum. Batch length is unrestricted; repeated shapes are allowed.
Under the imported exact asymptotic sum formula:

- If each individual log rank is at most L, the supremal gain is
  **(3 log 2 − 2)L + o(L)**.
- If all three matrix dimensions are at most N, the supremal gain is
  **(3/4 − 9√3/(8π)) log N + o(log N)**.
- Both caps have a unique limiting rank-weighted distribution of optimal
  matrix shapes. Near-optimal batches must asymptotically saturate the cap
  in rank weight.

All logarithms in these statements are natural. The first constant is
0.0794415416798… and the second is 0.1297549926505… . These results answer
explicit questions in the catalogued heterogeneous-matrix-batches paper.
They concern asymptotic bilinear rank and tensor powers, rather than a
one-shot arithmetic runtime or a fixed-size batch.

### Certified mean-payoff approximation

Under the catalogued polynomial max-norm contraction algorithm, a rational
concurrent mean-payoff game of binary length B can be approximated to k bits
in deterministic **poly(B,k)** bit time if every pure stationary action-pair
selection is irreducible. The theorem extends to games with one common
recurrent reference state and allows exponentially long transients.

The algorithm recognizes the structural condition and outputs a rational
value interval, rational stationary strategies, and a rational gain–bias
certificate. Its inequalities imply almost-sure liminf/limsup guarantees
against arbitrary history-dependent opponents. The certificate can be
verified independently in polynomial time. The result does not claim exact
threshold decision, strong polynomiality, or a solution for every concurrent
mean-payoff game.

## Imported premises and provenance

The ProveIt snapshot is
`e5cf580f3f474a983f3c1122c8a5af9cac276b42`.
The inspected external OpenAI snapshot is
`3344da59991ed94f9ba711217b29c1d760badfa6`.

The tensor part imports the exact asymptotic sum formula from
`docs/theorems/packages/theoretical-computer-science/asymptotic_sum_formula`.
The game part imports Theorem `thm:contraction` from the family-380.1
manuscript catalogued in `docs/theorems/web`.
Paths, pinned URLs, Git blob identifiers and SHA-256 hashes are recorded in
**provenance/**.

The new proof arguments were cross-checked in this research session. They
have not been externally refereed or checked in Lean. The paper distinguishes
source-relative novelty from unverified publication-priority claims.

## Reproduction

Python 3.10 or newer is suitable. Install the four packages in
`requirements.txt` for the symbolic checks, quadrature and figures. The game
certificate checker and integer batch generator use only the Python standard
library. A normal LaTeX installation with `pdflatex` and `latexmk` builds the
paper. Alternatively, Tectonic can build the same source with `make pdf-tectonic`.
The delivered PDF was built with Tectonic.

```bash
python3 -m pip install -r requirements.txt
make check
make figures
make pdf
```

The full numerical localization run is separate:

```bash
make diagnostics
make figures
```

The recorded full run is already included. It includes numerical searches
over spectral prices, explicitly labelled as diagnostics rather than global
optimality certificates. It can take longer than the exact checks.

Validate the supplied game certificates independently:

```bash
python3 code/verify_game_certificates.py --verify verification/games/game_certificates.json
```

Regenerate the included exact integer workload:

```bash
python3 code/generate_batch.py --bits 64 --mesh 20 --cutoff-parts 10 --weight-scale 10000
```

`--bits` is the individual asymptotic-rank cap in base-two bits; the paper's
natural-log cap is that number times log(2). The default example has 120
rational grid shapes and 701,334 summands encoded by multiplicities. It is
illustrative and is not asserted to attain the asymptotic constant at those
finite parameters. Dimension floors are certified by exact integer powers.

## What the programs implement

| Program | Purpose |
| --- | --- |
| `code/verify_tensor.py` | Symbolic loss/determinant/integral checks, rational grid cases, independent quadratures and optional numerical localization diagnostics |
| `code/generate_batch.py` | Exact integer dimensions and succinct multiplicities for an illustrative finite workload |
| `code/verify_game_certificates.py` | Structural recognition, closed-set witnesses, exact rational certificate verification and analytically generated examples |
| `code/make_figures.py` | Rebuilds the probability-density and localization figures |

The programs do **not** construct optimal tensor-rank decompositions or
implement the imported polynomial contraction solver. Their checks do not
verify the premises. The mathematical proof of the new game algorithm is
complete relative to the stated contraction interface, while the executable
game artifact is the independent certificate verifier.

## Files

- `research.pdf`, `research.tex`, `sections/`: complete research report.
- `figures/`: vector PDF and PNG versions of the scientific figures.
- `code/`, `requirements.txt`, `Makefile`: reproducible artifacts.
- `verification/tensor/`: symbolic checks, area values, diagnostic outputs,
  integer workload and recorded runs.
- `verification/games/`: exact game certificates and acceptance results.
- `verification/document_qa.json`: PDF build and page-layout checks.
- `provenance/`: source manifests and proof-audit notes.
- `SHA256SUMS`: checksums for the delivered files.
