# Proof review: removing the degree restriction

## Claim and status

The manuscript `quantum_degree_removal.tex` proves, under the stipulated ProveIt counting theorem and its explicit quantum energy construction, the following transfer.

For fixed constants C and epsilon > 0, an arbitrary two-local qubit Hamiltonian with at most Cn norm-at-most-one terms has a deterministic rational ground-energy interval of width epsilon n in bit time

`(L+n)^{O_{C,epsilon}(1)} 2^{O_{C,epsilon}(n log log log n / log log n)}`.

There is no maximum-degree condition. The bound holds for sufficiently large n; fixed additive shifts inside logarithms give an all-size version. Polynomial input encoding yields `2^{o(n)}`. With arbitrary polynomially many weighted two-local terms, a randomized algorithm instead obtains error at most `epsilon * sum_e ||h_e||`, with success probability at least 2/3 and the same exponential factor. Repetition and the median amplify confidence.

The qualitative `2^{o(n)}` proof is retained separately: it needs only an effective family of fixed-degree solvers and a uniform race. The explicit rate uses additional parameter extraction from the source construction.

The root and an independent research agent reviewed the proof. The second review separately checked the variable-degree resource extraction against the source. Neither found a remaining fatal gap. This is mathematical review with supporting computations, not formal verification or a claim of global publication priority.

## Exact accepted source interfaces

The pinned ProveIt snapshot is `e5cf580f3f474a983f3c1122c8a5af9cac276b42`.

- `docs/theorems/packages/theoretical-computer-science/quantum_energy_density_2026-12-01/quantum_energy_density.tex`, theorem label `thm:ground` (Theorem 1.1): the fixed-degree certified energy solver.
- In the same source, `lem:extensive-product`: the explicit constants for the order-two product formula; `eq:gate-bits`: rational local-gate precision; `sec:four-counts`: the uniform constant-width counting reduction; `sec:algorithm`: the output interval and local-observable contractions.
- `docs/theorems/web/anthropic/theoretical-computer-science/k-cnf-counting-and-eth/statements.md`, AF-E01: the exact counting premise. Only the clause-count branch at fixed width three is used for the quantitative extraction.

Source claims are accepted as requested, and are not certified independently here. Classical inputs are quantum Pinsker, the classical-record Holevo entropy bound, rational weak semidefinite optimization with a well-conditioned interior point, and matrix Hoeffding. The paper cites Brandao–Harrow and Bergamaschi for the information and high/low-degree precedents, de Klerk–Vallentin for SDP bit complexity, and Tropp for matrix concentration.

## Points checked in the proof

1. **The hub subsystem retains entanglement.** All high-degree qubits are treated as one system of dimension `2^h`; no product assumption inside the hub subsystem is made.
2. **The conditional-information argument is nonadaptive.** Each light qubit is chosen by the averaged conditional mutual information over the prior classical record. The resulting chain has budget at most `S(A) <= h log 2`. An appropriate prefix therefore leaves every unmeasured qubit with small conditional information. Each light qubit is measured at most once.
3. **Tomography has a dimension-independent inverse bound.** The six-outcome Pauli POVM gives trace-norm reconstruction loss at most 3. Combined with Pinsker and Jensen, the relevant error is `3 sqrt(2 I(A:Y_v | Z))`.
4. **There is no circular state choice.** Information rounding is applied to a ground state before the deletion set is chosen. The lemma retains the actual deleted-norm quantity `Delta_T`, not only its coarse incidence-degree bound.
5. **The degree gap controls both losses.** An interval of intermediate degrees has small total incidence mass. Deleting it costs at most `epsilon n/64`. The resulting ratio between hub and light thresholds allows deletion of at most `A h` selected light qubits for another `epsilon n/64`.
6. **The moment net has only `exp(O(h))` points at fixed accuracy.** Its grid includes both endpoints and uses a fixed mesh independent of h. The hub SDP has the penalty `W * max_j |moment_j-y_j|`; an incorrectly chosen sum of coordinate penalties would lose the stated rate. The product-energy sandwich includes both directions and a `2 W eta` discretization error.
7. **The SDP time is polynomial in matrix dimension, hence `exp(O(h))`.** It is not exponential in `2^h`. The strict point `rho=I/2^h, t=3` has inverse-polynomial interior radius. The paper gives an explicit rational weak-feasibility repair using `(rho+xi I)/(1+2^h xi)` and tracks its objective error.
8. **Every enumerated candidate is an upper bound.** Adding back the actual norms deleted in both stages makes each candidate safe. Existence of one good deletion set gives total excess at most `7 epsilon n/64`, leaving ample slack in the requested interval.
9. **Fixed-accuracy calls stay fixed-accuracy.** Every surviving light instance uses the accepted solver at per-qubit accuracy `epsilon/128`; no dependence on the original n is hidden in its accuracy parameter.
10. **The qualitative machine is uniform.** Every cutoff program is correct and effective. A fair race converts arbitrarily small positive linear exponential rates into a single `2^{o(n)}` machine without guessing the source's convergence rate.
11. **The explicit rate tracks all variable-degree factors.** At locality two and product order two, the source gives `C_* <= 26 d^3 16^d`, inverse step `O_a((d+1)^{3/2}4^d)`, gate count `O_a(N(d+1)^{5/2}4^d)`, bit precision `O_a(d+1)`, and counting size `S <= K_a N(d+1)^4 4^d`. Fixed local matrix size and clause width keep all polynomial degrees absolute. Taking the surviving degree below `(log_2 log_2 n)/32` gives `S=O(n(log n)^{1/8})`; light counting time is dominated by the deletion-set enumeration time.
12. **Dense sampling preserves the scale and bit model.** The Pauli coefficient sum is at most 15 times the original sum of term norms. Matrix Hoeffding needs `O_epsilon(n)` samples because the ambient matrix dimension is `2^n`. Dyadic cumulative probabilities with a fixed random-bit budget avoid unbounded rejection sampling.

## Computational and document checks

Run `python verify_quantum_degree_removal.py` to regenerate `quantum_verification.json`. Dependencies are Python 3 and NumPy. With deterministic seed 20261202, the script passes 240 tomography/Pinsker instances, 12 conditional-entropy-chain instances, 500 moment-penalty inequalities, 12 exact rational error ledgers, and 50 exact degree-constant substitutions. These are finite sanity checks and do not implement the imported model counter or establish the asymptotic theorem by experiment.

Build with `tectonic quantum_degree_removal.tex`. The final PDF was compiled successfully and every page visually inspected, including the explicit-rate section. There are no overfull boxes; two harmless underfull bibliography warnings remain.

## Scope boundaries

The result is for **two-local qubit** Hamiltonians and fixed positive error parameters. A higher-locality extension would require controlling the hub's correlations with several light qubits together; the one-qubit argument does not prove this automatically. The sparse algorithm is deterministic; the arbitrary weighted extension uses random sampling. The paper does not assert inverse-polynomial absolute energy accuracy, relative accuracy in the ground energy, a polynomial-time QMA algorithm, efficient physical state preparation, or resolution of quantum PCP. The onset of the stated asymptotic improvement can be enormous because the constants in the degree-gap construction depend strongly on C and epsilon.

The contribution is a new transfer relative to the inspected ProveIt catalog: removing its bounded-degree hypothesis at fixed additive-density accuracy and extracting an explicit rate. The information-rounding and high/low-degree techniques themselves have established precedents.
