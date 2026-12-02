# Two extensions of results in ProveIt

Prepared for Vladimir Reshetnikov, December 1, 2026.

This archive contains two research manuscripts with complete mathematical
proofs, their editable LaTeX sources, compiled PDFs, figures, reproducible
computations, and pinned provenance. The supplied repository claims are
accepted as requested. The new conclusions are proved in the manuscripts.

## Start here

| Manuscript | Files | Principal contribution |
| --- | --- | --- |
| Sharp curvature costs and exact shell filling for noncommuting matrix currents | `clifford_currents/paper.pdf`, `clifford_currents/paper.tex` | A sharp commutator energy cost, anisotropic bounds with an optimal uniform lattice correction, and an exact all-density solution for isotropic Clifford currents. |
| Optimal observation budgets in weakly disordered tree reconstruction | `disorder_allocation/paper.pdf`, `disorder_allocation/paper.tex` | Exact allocation duality, three sharp cost regimes, an explicit critical crossover, and transfer from the limiting Gaussian problem to the accepted disordered tree model. |

The papers are 13 and 16 pages, respectively. Their source introductions,
theorem statements, and final scope sections explain which claims are new
deductions and which facts were imported.

## Matrix-current result

On the probability-normalized torus `(R / 2πZ)^d`, take Hermitian Clifford
matrices `C_i`, constant density `R = ρ I_m`, and currents `J_i = ρ a_i C_i`.
The states are one-particle ensembles `0 ≤ Γ ≤ I`, with finite kinetic energy.
For `S = sum_i |a_i|` and `0 < ρ ≤ 1`, the minimum energy satisfies

`mρ S² ≤ F_d(ρ,a) ≤ mρ [S² + {S}(1 − {S})]`.

It is exactly `mρ S` for `0 ≤ S ≤ 1` and exactly `mρ S²` for integral `S`.
The extra quadratic energy is the trace-absolute commutator cost of the
constant connection. Both coefficients in that lower bound are sharp.

For equal currents, the exact answer at every density is a capacitated
two-moment minimization on signed lattice radii. Its minimizer fills an
interval, has at most two partially filled boundary shells, and admits an
explicit global dual certificate. A full matrix reconstruction proves the
converse, so this is an exact solution of the original constrained problem.

The result is restricted to the stated Clifford class. It does not assert a
curvature inequality for arbitrary spatially varying matrix connections.
The proof uses standard Fourier analysis and matrix algebra and does not
require the repository's deep Lieb–Thirring theorem.

## Observation-allocation result

In the accepted weak-disorder limit, the information amplitude is
`Y = c sqrt(Gamma(ν/2, rate=1))`. A normalized budget `B` has conditional
error `e(BY)`, where `e` is the exact four-hypothesis Gaussian error curve.
The paper determines the least expected budget at mean error `δ`.

For `δ → 0`, the optimized cost grows as a sharp constant times

| Information exponent | Optimal expected budget | Common budget in every environment |
| --- | --- | --- |
| `0 < ν < 1` | `δ^(-(1−ν)/ν)` | `δ^(-1/ν)` |
| `ν = 1` | `log²(1/δ)` | `δ^(-1)` |
| `ν > 1` | `log(1/δ)` | `δ^(-1/ν)` |

All leading constants are specified and proved. For `L = log(1/δ)` and
`ν = 1 + η/L`, the optimized cost divided by `L²` converges to

`[6 / (c sqrt(π))] (η − 1 + exp(−η)) / η²`,

continued at `η = 0` by `3 / (c sqrt(π))`, uniformly on compact η-intervals.

The observer knows the environment and chooses the budget before observing
the repeated experiments. The cost counts independent repetitions of the
limiting far-boundary experiment; it does not count individual vertices read.
For the actual tree model, weak disorder tends to zero at a fixed target
error first. The critical crossover is a theorem about the exact limiting
Gamma family, not a joint finite-disorder limit.

## Proof, novelty, and verification

These are proposed new results relative to the inspected ProveIt collection
and targeted primary-source searches. Historical priority and external
consensus that they constitute breakthroughs have not been certified.
Established antecedents, including non-Abelian spin-current methods and
power allocation over fading channels, are credited in the papers.

Both manuscripts received an independent AI-assisted mathematical review.
No material gap remained at delivery. The PDFs were compiled and every page
was visually inspected. These statements describe the review performed;
they are not claims of journal peer review or proof-assistant certification.

Exact finite algebra checks and numerical calculations passed. The universal
statements follow from the proofs, not from finite tests. See `PROOF_STATUS.md`
and each paper's checks directory for the distinction and recorded residuals.

## Provenance

Repository: https://github.com/VladimirReshetnikov/ProveIt

Pinned commit: `54e62a54e3b73b6327180eac349e94d11398c9e8`.

The `docs/theorems` package index and theorem inventory were examined, as was
the `web` catalog. The selected source lineages include OpenAI web families
262 (matrix Lieb–Thirring results) and 229 (four-state reconstruction).
Exact paths, links, and Git blob identifiers are recorded in
`clifford_currents/provenance/source_manifest.json` and
`disorder_allocation/source_manifest.json`. Source manuscripts are linked
rather than copied wholesale into this archive.

## Reproduce

The prebuilt PDFs and figures are ready to read. To regenerate them, use
Python 3.12 with the packages in `requirements-tested.txt` and a standard
pdfLaTeX installation, then run `bash reproduce.sh` from this directory.
TeX Live or MiKTeX with the usual AMS, Latin Modern, graphics, hyperref,
cleveref, microtype, geometry, enumitem, fancyhdr, and needspace packages is
sufficient. Both manuscripts have inline bibliographies; BibTeX is unnecessary.

Individual commands are documented in each manuscript directory. Rebuilding
may change PDF metadata, and floating-point residuals can vary slightly by
platform. `SHA256SUMS.txt` records the files as delivered, before any rebuild.

