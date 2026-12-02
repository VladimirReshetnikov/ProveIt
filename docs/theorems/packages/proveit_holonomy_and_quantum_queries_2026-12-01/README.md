# Exact ring functionals and quantum permutation queries

Prepared for Vladimir Reshetnikov, December 1, 2026.

This archive contains two complete mathematical papers developed from the ProveIt theorem collection, including its `web` subdirectory. Each paper includes precise hypotheses, full proofs, source attribution, and boundaries on its claims.

The repository snapshot is `102645a403590ae717752071c17419bd54209d16`. Its underlying OpenAI catalog snapshot is `3344da59991ed94f9ba711217b29c1d760badfa6`.

## Read first

| Paper | Main contribution | Assumptions beyond standard mathematics |
| --- | --- | --- |
| `holonomy_kinetic_energy.pdf` | Exact density–current constrained kinetic energy on a ring; density-zero screening; sharp Pauli saturation; all-filling formula; Slater and locality obstructions | None. The source package supplies the gauge-elimination idea, which is rederived with the periodic boundary condition. |
| `quantum_permutation_queries.pdf` | Exact query classification for irreducible permutation oracles; exponential ancillary-resource separation for staircase representations | The universal tensor-square and staircase theorems in OpenAI family 205, accepted as requested. |

The corresponding `.tex` files are complete source manuscripts. The holonomy paper includes the figure in `figures/`; keep that directory beside the source when rebuilding.

## 1. Exact fermionic kinetic energy on a ring

Let the circle have length $L$ and $m$ internal channels. Minimize

\[
T(\Gamma)=\operatorname{Tr}(-\partial_x^2\Gamma)
\]

over positive trace-class one-particle density matrices $0\le\Gamma\le I$, with periodic finite-energy orbitals, prescribed matrix density $R=\rho I_m$, and full matrix current $J=\rho A$. Here $A(x)$ is Hermitian, $\rho=h^2$, $h\ge0$ is periodic $H^1$, and $0<\nu=\int\rho\le1$.

Solve $U'=iAU$, $U(0)=I_m$, and let $W=U(L)$ be its holonomy. If $e^{i\theta_j}$ are the eigenvalues of $W^*$, with $0\le\theta_j<2\pi$, then the exact minimum is

\[
\boxed{\mathcal F_L(\rho I_m,\rho A)
=m\int|h'|^2+\int\rho\operatorname{tr}(A^2)
+\frac{\sum_j\theta_j(2\pi-\theta_j)}{\int\rho^{-1}}.}
\]

The convention is $1/\infty=0$. Every minimum is attained by a state of rank at most $2m$.

This exact functional yields several further theorems:

- **A density zero screens holonomy completely.** If $h$ vanishes anywhere, $\int\rho^{-1}=\infty$, and the global correction disappears. Rank $m$ suffices. If $h>0$, the correction vanishes precisely for $W=I_m$.
- **Sharp Pauli threshold above low filling.** For positive density, the same lower bound can be saturated at arbitrary mass exactly when the larger eigenvalue of each explicitly given $2\times2$ Gram matrix is at most one. This gives a density-dependent sharp extension beyond $\nu\le1$.
- **All fillings at constant density.** For $\rho=\nu/L$, a two-branch closed formula solves the infinite Fourier occupation problem at every $\nu>0$. Its proof supplies exact primal occupations and a quadratic dual certificate.
- **Fermi parity.** At integer filling $q$, the exact residual is a known bulk term plus $qL^{-2}\mathfrak h((-1)^{q-1}W)$, where $\mathfrak h(W)=\sum\theta_j(2\pi-\theta_j)$. The preferred holonomy alternates with the parity of $q$.
- **Slater representability.** At mass one per channel, a single Slater projection of rank $m$ represents the fields exactly when the density has a zero or $W=I_m$. Ensemble states always suffice.
- **No finite-derivative local integral formula.** Two smooth traceless currents can have equal spatial means and identical integrals of every translation-invariant function of any finite jet, yet have exact minimum energies differing by $2\nu\pi^2/L^2$. The construction permutes the same four noncommuting smooth pulses.

The matrix current is essential. Prescribing only scalar charge current is a different problem. “Slater” here means a single determinant; the result makes no claim excluding all pure correlated many-particle states.

### What is and is not new

The source package proves current elimination on the line. This paper retains the ring's boundary twist and solves the residual variational problem. Gauge covariance and the scalar isoholonomic phase inequality are established results and are credited. The proposed contribution is the exact constrained functional together with its Pauli, density-zero, parity, representability, and locality consequences. No historical priority is certified by the bounded literature search.

## 2. Exact queries for irreducible permutation oracles

An unknown $g\in S_n$ is accessed through one fixed chosen irreducible unitary representation $U_\lambda(g)$. One query applies that whole unitary. This is **not** the usual point-query oracle $i\mapsto g(i)$, and no efficient implementation of the representation, probe state, or measurement is asserted.

Under the accepted family 205 tensor-square input, the minimum number of exact queries, optimized over the choice of irreducible representation, is

\[
Q_{\rm irr}(n)=
\begin{cases}
0,&n=1,\\
\infty,&n=2,\\
3,&n=4,9,\\
2,&n\ge3,\ n\notin\{4,9\}.
\end{cases}
\]

The lower bounds allow arbitrary adaptive operations and unrestricted ancillas. Parallel protocols attain every finite value. The exceptions $4,9$ have explicit certificates and need no unqueried ancilla with three queries.

For the staircase partition $\rho_m=(m,m-1,\ldots,1)$, let $n=m(m+1)/2$, $d_m=\dim S^{\rho_m}$, and $p_m=d_m^2/n!$. Then

\[
p_m=\frac{n!}{\left(\prod_{j=0}^{m-1}(2j+1)^{m-j}\right)^2}
=\exp[-(\log8-2)n+o(n)].
\]

The exact resource consequences are

\[
P_{\rm opt}(1)=p_m,\qquad
A_2\ge\lceil p_m^{-1}\rceil,\qquad
A_3\le\lceil p_m^{-1/2}\rceil,\qquad
A_4=1.
\]

Here $A_k$ counts the dimension of an **unqueried ancilla in a parallel protocol**. Queried registers are separate resources, so these inequalities do not claim a reduction in total memory. In ancillary qubits, two exact queries require at least $0.1146099182\,n+o(n)$, whereas three queries need at most $0.0573049591\,n+o(n)$, and four need none. The paper also derives the full asymptotic equivalent, including its Barnes $G$ constant.

The full parallel success formula is

\[
P_V(k,a)=|G|^{-1}\sum_\tau d_\tau\min\{d_\tau,a\,m_\tau(k)\},
\]

where $m_\tau(k)$ is the multiplicity of the irreducible $\tau$ in $V^{\otimes k}$. The representation-theoretic gate-discrimination framework is prior work, explicitly credited. The new application is the symmetric-group classification and quantitative staircase separation derived from the accepted source input.

## Verification and proof status

Both papers contain full mathematical proofs. Neither is a Lean formalization or an independently refereed publication. The quantum paper uses exactly the two stated nonclassical inputs; finite computations do not reprove those imported theorems.

The archive includes:

- `code/verify_holonomy.py`: exact rational occupation certificates, independent SciPy linear programs, matrix-ODE diagnostics, nonconstant-density minimizers, pulse products, and threshold consistency checks.
- `code/verify_quantum_queries.py`: exact Murnaghan–Nakayama character calculations, hook dimensions, full row orthogonality, and tensor multiplicities.
- `code/verify_exceptional_characters.py`: an independent Frobenius/Vandermonde coefficient method for both degree-nine certificates.
- `verification/holonomy_checks.json`, `data/quantum_query_checks.json`, and `verification/independent_character_checks.json`: successful recorded checks.
- `verification/independent_review.md`: mathematical review of the quantum proof and independent finite-certificate verification.
- `source_manifest.json` and `data/quantum_sources.json`: input statements, stable source URLs, provenance, and novelty boundaries.

The holonomy checks include 8,142 exact rational primal-dual cases, 552 integer-filling identities, 304 independent linear programs, 24 pulse permutations, 1,200 Pauli-threshold consistency checks, 48 phase-minimum checks, and 25 sinusoidal threshold checks. The complete mathematical proofs establish the results for all allowed parameters.

## Rebuilding

The character verifiers require only Python's standard library. The holonomy diagnostics and plot generator use NumPy, SciPy, and Matplotlib as listed in `requirements.txt`. Compilation requires a standard TeX installation with `pdflatex`, `latexmk`, AMS packages, Latin Modern, `microtype`, `geometry`, `hyperref`, `xurl`, `fancyhdr`, and `enumitem`.

```bash
python3 -m pip install -r requirements.txt
python3 build.py
```

To also rerun all numerical and exact checks:

```bash
python3 build.py --checks
```

The build script uses local caches if TeX's prebuilt format or font map is missing. It changes no system configuration. Individual scripts may also be run directly; see their module documentation. `SHA256SUMS` records the delivered file hashes.
