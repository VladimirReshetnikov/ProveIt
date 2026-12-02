# Independent review of the three research results

Reviewer: tensor-frontier agent. Review performed December 2, 2026.

Status: no unresolved mathematical gap was found in the reviewed statements, relative to their explicitly accepted source inputs. This is a proof review, not a formal verification or a certification of global novelty.

## Quantum degree removal

Reviewed `research/algorithmic/quantum_degree_removal.tex`, including the explicit variable-degree extension, against the source `quantum_energy_density.tex`.

1. The entropy budget is sound. The measured outcomes form a classical register, so the chain rule and the Holevo bound give total conditional mutual information at most $S(A) \le h \log 2$. Selecting a maximum averaged conditional mutual information among the remaining qubits yields one prefix with every remaining single-qubit quantity below $h \log 2 / \ell$. No adaptation to a measurement outcome is required.
2. The reconstruction factor of $3$ for the six-outcome qubit POVM is correct: the trace norm of its image is one third of the sum of the three coefficient-block trace norms. Conditional averaging and Pinsker's inequality give the stated square-root loss.
3. Measuring the deleted set preserves the averaged unmeasured state. Replacing the remaining state by a product of its $A$ and $B$ marginals preserves both internal energies. The single-qubit bounds control the crossing energies. The corrected use of the actual removed norm $\Delta_T$ makes the energy accounting consistent.
4. Both directions of the penalized SDP/net inequality hold, even for an unrealizable grid moment vector. The strictly feasible point $\rho = I / 2^h$, $t = 3$ gives an interior radius that is inverse polynomial in the matrix dimension $2^h$. Rational feasible approximation and repair therefore cost $2^{O(h)}$ times a polynomial in the bit parameters.
5. The degree-gap deletion, hub bound, and enumeration count are compatible. Every cutoff algorithm remains correct regardless of its runtime. The uniform-race argument therefore produces one subexponential machine from the effective family.
6. The explicit degree dependence was checked against the upstream formulas. With $k = 2$ and $p = 1$, the constants satisfy $N_* \le 2d4^d$, $a_* \le 5d4^d$, $B_* \le 78d^2 16^d$, and $C_* \le 26d^3 16^d$. Rescaling terms of norm at most $2$ costs a factor of $8$ in $C_*$ and a factor of $2$ in the allowed step. The number of repetitions is $O_a((d+1)^{3/2}4^d)$; the local gate count is $O_a(N(d+1)^{5/2}4^d)$; precision is $O_a(d+1)$. Hence $S \le K_a N(d+1)^4 4^d$. No hidden polynomial degree depending on $d$ remains: matrix dimensions are at most $4$, clause width is $3$, gate powers have fixed order, and each term uses at most $16$ local contractions.
7. Choosing surviving degree at most $(\log_2 \log_2 n)/32$ gives $S = O(n(\log n)^{1/8})$ and counting exponent $O(n/(\log n)^{3/8})$. Enumeration of the deleted set has exponent $O(n \log\log\log n / \log\log n)$, which dominates the counting, grid, and SDP costs. This yields the claimed explicit rate.
8. Dense sampling uses the correct scaling $G = (n/s)\sum_i X_i$, preserves term norm at most $1$ when $s \ge n$, and produces $O_\epsilon(n)$ terms. The inequality $W \le 15\sum_e \lVert h_e\rVert$ converts the guarantee to the stated interaction-norm scale. Dyadic cumulative probabilities give a fixed random-bit budget with controllable total variation error.

The scope restrictions are necessary and respected: fixed accuracy, two-local qubits, polynomial encoding length for a pure $2^{o(n)}$ statement, and the accepted exact-counting and bounded-degree solver inputs. No physical state-preparation, relative ground-energy, or quantum-PCP conclusion follows.

## Scalar coefficient and scalar-series results

Reviewed the final delivered manuscript, `research/lower_bounds/scalar_coefficients.tex`. Its substantive proof sections were compared with the previously reviewed draft, `research/lower_bounds/scalar_series_results.tex`. The characteristic reduction, Hessian simulation, open Hankel-family argument, Fourier specialization, and upper bounds are unchanged mathematically. The final manuscript adds presentation, references, scope explanations, and reproducibility information. It also incorporates the recommended positive-base-point qualification for real logarithms and arbitrary real powers.

1. Cubic nilpotent extraction correctly yields $6[t^{2m-2}]UVW$, with $m = \lfloor N/2\rfloor + 1$ and shift $d \in \{0,1\}$; all inserted degrees fit within $N$. Reverse differentiation with respect to $W$ gives every coefficient of $UV$ at constant-factor overhead. Common nilpotent parameters across $J$ independent blocks preserve the uniform batch lower bound.
2. Rational circuits are handled at a generic regular base, so no invalid denominator specialization occurs. Cubicity makes the extracted third-order coefficient independent of the base.
3. In characteristic $2$, the monomials $a_j^2 a_{N-2j}$ are distinct formal monomials and involve $\Theta(N)$ inputs. In characteristic $3$, Frobenius reduces the output to a single cube or zero. These are formal-polynomial assertions, not finite-field truth-table identities.
4. The $C^2$ Hessian-vector simulation uses $O(a^2s+N)$ terms for fixed arity $a$. For implicit networks, the forward $B$ and reverse $B^{\mathsf T}$ systems are uniquely solvable; binary summation auxiliaries cost linear size in the local derivative graph. No vector primitive or unbounded-arity oracle is introduced.
5. The coefficient map to the free Hankel parameters has a triangular Jacobian with nonzero diagonal $b(d-2)a_1^{d-3}$ when $a_1 \ne 0$. Thus every open input patch produces an open set of independent Hankel parameters.
6. A real open subset forces the full complex affine Hankel family into the complex Zariski closure. This uses only polynomial relations on Hessian matrices, not analytic continuation of the arbitrary primitives.
7. For $m = \lfloor(N-d+2)/2\rfloor$, all chirp coefficients $g_k$ used in the leading block are free. The factorization $q^{(i+j)^2} = q^{i^2}(q^2)^{ij}q^{j^2}$ gives a Fourier block of order $m$, up to diagonal scaling and index permutation. Closure survives restriction and scaling, with an additional cost of at most $O(m)$.
8. The Hessian rank used for the nonscalar comparison is $N-2$ at $A=t$, hence generically. Each multiplication or division contributes rank at most $2$ after chain-rule propagation, so the linear nonscalar lower bound is correct.
9. Newton-doubling upper bounds sum geometrically to $O(M(N))$. Fixed-series upper bounds are asserted only for the specifically justified polynomial, rational, exponential, logarithm, and power families. The final statement correctly requires a positive base point for the real logarithm and arbitrary real powers.

The final manuscript introduces no substantive proof change requiring an additional qualification beyond its stated assumptions. The distinction between total scalar-operation complexity and nonscalar complexity remains explicit.

## Local algebra result

The accompanying `proof_and_novelty.md` records the algebra-specific audit. The final reference implementation has **27,102 passing finite checks**, including **4,096** exhaustive associativity checks for the **16-element** algebra at $n = 1$ over $\mathbf F_2$, **500** explicit comparisons of the easy and hard algebras' unary functional calculus, and exact rational checks of the rectangular exponent formula.

The final proof distinguishes formal unit inversion from inversion on literal $\mathbf F_2$-rational points. It restricts optimal chart-pair assertions to the strictly superlinear range, where the additive $O(D)$ composition term cannot mask a lower bound. The final seven-page `local_algebras.pdf` was rendered and visually inspected in full; no clipping, overlaps, or missing glyphs were found.
