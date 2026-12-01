# Independent mathematical review

**Review date:** November 30, 2026.

**Scope:** This is an independent review by a second AI research agent of the mathematical construction developed in this session. It is not external expert peer review, a journal referee report, or a Lean verification. The review takes the source repository's single-fold representation theorem as an assumption, as requested by the user. It checks the deductions from that theorem, their quantifiers, and their relationship to earlier work.

## 1. Source assumption and its effective meaning

The source theorem is Theorem 1.1, labelled `thm:main`, of OpenAI's *Single-fold Diophantine representations* (September 24, 2026). It supplies, for every computably enumerable relation, one integer polynomial with exactly one **complete** natural-number witness tuple for each member and no tuple for a nonmember. Counting the entire tuple is essential here.

The checked repository pin is `3344da59991ed94f9ba711217b29c1d760badfa6`. The relevant source files are:

- `preprints/Single-fold-Diophantine-representations-September-24-2026/build/main.tex`, Git blob `60147477ed846266eca23e259cfcadcce5645881`.
- `preprints/Single-fold-Diophantine-representations-September-24-2026/build/consequences.tex`, Git blob `74c1b0001e64a52c1aa5c4a1a5ad534dca169abb`.

The source explicitly does **not** provide numerical values for some fixed arithmetic constants, the final universal polynomial's coefficients, or a procedure that numerically selects those constants. Its undecidability corollary uses the valid distinction between an existing fixed finite code, which can be hard-coded into an existing Turing machine, and a displayed numerical code that a reader can run immediately.

The present construction has the same limitation. It proves the existence of a fixed finite-mode, fixed-degree family. It gives an explicit compiler **given** a representing polynomial, but does not instantiate the source's missing universal coefficient table. A demonstration on small supplied polynomials verifies the compiler and algebraic identities; it is not a numerical construction of the universal halting Hamiltonian.

## 2. Parsimonious quadratic compilation

Let `P` be a fixed integer polynomial for the universal c.e. relation

\[
 U(a,e)\quad\Longleftrightarrow\quad e=0\ \text{or}\ \bigl(e\geq1\text{ and }e-1\in W_a\bigr).
\]

The relation is c.e. uniformly in the enumeration index `a`. A single-fold representation therefore exists with one fixed number of witnesses.

Write `P=P_+-P_-`, with both polynomials having nonnegative integer coefficients. Compile both into fixed addition/multiplication circuits on natural-number inputs. Introduce one auxiliary variable for each gate and impose its defining equation. Gate equations have the forms `u-v-w=0`, `u-vw=0`, and `u-c=0`; equate the two final outputs. All gate values are natural numbers and are determined uniquely in circuit order. Thus the compilation preserves the exact number of complete solutions, not merely existence.

This avoids an important pitfall: representing an arbitrary signed intermediate value as an unrestricted difference of two natural variables creates infinitely many equivalent encodings and destroys uniqueness. Splitting the positive and negative polynomials before constructing the circuit avoids that problem.

For fixed mode count, compile the universal polynomial **before** specializing `a`. This keeps the gate layout and the number of variables independent of `a`. Specialization is then ordinary computable integer arithmetic and does not increase the degree in the remaining variables. Write the resulting quadratic equations as `q_j(a,e,x)=0`.

## 3. Selector and homogenization check

For a polynomial `q(y)` of degree at most two, use its literal homogeneous polynomial

\[
 q^h(b,y)=\sum_{|\alpha|\leq2}c_\alpha b^{2-|\alpha|}y^\alpha.
\]

This formula involves no division by `b` and is defined at `b=0`. Let `y=(e,x)` and let `R` be the total number of variables `(b,e,x)`. Define

\[
 T_a(b,e,x)=[b(b-1)]^2+(1-b)^2\left(e^2+\sum_i x_i^2\right)
             +\sum_j q_j^h(a;b,e,x)^2.
\]

Every summand is a square of an integer at a natural lattice point. Therefore:

1. `T_a=0` forces `b=0` or `b=1`.
2. For `b=0`, the selector terms force `e=x=0`; every homogeneous quadratic also vanishes there.
3. For `b=1`, the remaining equations are exactly the original quadratic system.

Consequently the zeros consist precisely of the known all-zero vacuum and one point `(1,e,x)` for every `U(a,e)`. No extra projective points at `b=0` survive the selector. The degree of `T_a` is at most four.

## 4. Fixed Hamiltonian family and spectral promises

On the occupation basis of `R` bosonic modes, define the diagonal polynomial

\[
 H_a=e+b+2R\left(1+b+e+\sum_i x_i\right)T_a.
\]

It has degree at most five in the commuting number operators, hence degree at most ten in creation/annihilation operators. The latter is a degree bound on the polynomial, not a claim of two-body interactions or geometrical locality between modes.

The vacuum has energy zero and is the unique ground state. The guaranteed solution with `e=0,b=1` has energy one. All other energies are positive integers. Hence the gap is **exactly one**, independent of `a`.

At a point where `T_a>0`, integrality gives `T_a>=1` and

\[
 H_a\geq 2R(1+b+e+\sum_i x_i).
\]

For any fixed energy threshold, this bounds the occupations of every nonzero-penalty point. The zero-penalty points below that threshold have bounded `e` and at most one witness each. Thus every spectral sublevel is finite. The diagonal self-adjoint realization has compact resolvent, with finite-support occupation vectors forming a core.

This compactness argument is valid but does not give a computable bound on the locations of the exceptional witness states. That distinction is the mechanism behind the result, not a defect in the compactness proof.

## 5. Heat trace and exact Turing degree

For every positive computable inverse temperature `beta`, the heat trace splits as

\[
 Z_a(\beta)=1+e^{-\beta}+C_a(\beta)
              +\sum_{n\in W_a}e^{-\beta(n+2)},
\]

where `C_a` sums only the points with `T_a>0`.

The predicate `T_a>0` is decidable at each lattice point. The previous lower bound dominates its summands by a product of geometric series. For example, the sum outside the box `0<=n_i<=M` is bounded above by

\[
 \frac{R e^{-2R\beta}e^{-2R\beta(M+1)}}{(1-e^{-2R\beta})^R}.
\]

This is an effective tail bound. It proves that `C_a(beta)` is a computable real, uniformly given the fixed polynomial, `a`, and a computable positive `beta`. The exceptional series has an effective geometric tail when membership in `W_a` is available, proving the upper Turing reduction.

For the reverse reduction, enumerate `W_a` without repetitions and let `s_t` be the partial weighted sum. Suppose an oracle supplies arbitrarily accurate rational enclosures for the entire weighted sum `A`. To decide membership of `n`, run the enumeration while improving these enclosures. If `n` appears, answer yes. Otherwise choose a positive rational smaller than its weight `exp[-beta(n+2)]`; once a rational upper bound for `A-s_t` is smaller than that rational, answer no. This certificate is sound because an as-yet-unlisted member would contribute its entire positive weight to the residual. It eventually appears for every nonmember because the residual tends to zero.

No superincreasing or superdecreasing coding hypothesis is required. Positivity, effective positive individual weights, and convergence suffice for the lower reduction. Therefore

\[
 \deg_T Z_a(\beta)=\deg_T W_a.
\]

The claim applies to every c.e. degree and every positive computable temperature parameter. It does not assert that all these reals are Martin-Lof random, nor that they have a specified randomness rate.

## 6. Spectral counting check

Let `N_a(L)` count eigenvalues at most the nonnegative integer `L`, with multiplicity. Then

\[
 N_a(L)=1+\mathbf1_{L\geq1}+B_a(L)
               +\#\{n\in W_a:n+2\leq L\}.
\]

Here `B_a(L)` counts positive-penalty points. It is computable by searching the explicitly bounded occupation region `2R(1+sum n_i)<=L`. Subtracting the computable terms and taking consecutive differences recovers the characteristic function of `W_a`. Conversely membership in `W_a` computes the displayed finite count. Thus the counting function has exactly the same Turing degree.

The assertion concerns a counting function on finite sublevel sets. It does not say that the spectrum is continuous, that the resolvent fails to be compact, or that the ground state is unknown.

## 7. Regularization and its limitation

For every positive computable `epsilon`, adding `epsilon sum_i N_i` gives a computable heat trace. The operator is still diagonal and satisfies

\[
 H_a+\epsilon\sum_i N_i\geq\epsilon\sum_i N_i.
\]

A product-geometric occupation bound now controls **all** states, including the exceptional witnesses. The vacuum stays the unique ground state and the gap remains at least one. The traces increase to the unregularized trace as `epsilon` decreases to zero.

If `W_a` is undecidable, there cannot be a computable convergence modulus even along `epsilon=2^{-k}`: such a modulus, together with the computable regularized traces, would compute the limiting trace. This makes precise the distinction between a known gap and effective occupation confinement.

An arbitrarily small coefficient of `sum N_i` is an unbounded operator perturbation. Its effect does not contradict bounded-operator perturbation statements.

## 8. Robust input-family corollary

For a single-fold representation of the halting set, specialize the input first and apply the same selector construction to the remaining witnesses. With `R` now denoting this family's fixed number of modes, put

\[
 D_e=1-b+2R(1+b+\sum_i x_i)T_e.
\]

The vacuum has energy one; a halting witness has energy zero and is unique. At every positive-penalty point,

\[
 D_e\geq1+2R+(2R-1)b+2R\sum_i x_i\geq3.
\]

Thus both cases have a unique ground state and a gap at least one. For any bounded self-adjoint perturbation `B` with norm at most `1/8`, the eigenvalue min-max principle gives shifts at most `1/8` and a gap at least `3/4`.

At inverse temperature two, in the nonhalting case,

\[
 \operatorname{Tr}e^{-2D_e}
 \leq e^{-2}+\frac{e^{-6}}{1-e^{-2}}<0.139.
\]

The eigenvalue shift estimate then gives

\[
 \operatorname{Tr}e^{-2(D_e+B)}<\tfrac14.
\]

In the halting case the single ground-state contribution is at least `exp(-1/4)>3/4`. This proves the claimed constant-separated thermal decision problem. Trace comparison must be deduced from ordered eigenvalues; matrix exponentiation is not being assumed operator-monotone.

For an algorithmic decision statement, take `B=0` or one fixed explicitly computable bounded perturbation. The stability assertion can quantify over arbitrary bounded self-adjoint `B`, but an arbitrary noncomputable operator is not itself a finite algorithmic input. A normalized shift produces bounded nearest-neighbor hopping in the occupation graph, but is not a polynomial in the ladder operators. The degree-ten guarantee applies to the unperturbed polynomial model unless a separate polynomial construction is proved.

## 9. Novelty and verification boundaries

The following earlier results must be credited:

- Kieu already used Diophantine polynomials in number operators and explicitly observed in 2006 that single-fold representations would resolve a ground-state degeneracy issue. Unique witnesses mapped to unique ground states are therefore not a new conceptual connection.
- Chabaud, Joseph, Mehraban, and Motamedi proved undecidability/RE-hardness of unrestricted bosonic ground-energy problems, including a degree-eight polynomial construction. The present result does not establish the first undecidable bosonic Hamiltonian problem.
- Tadaki, and Baez and Stay, studied algorithmic thermodynamics and noncomputable partition functions. Encoding halting information in a positive Gibbs sum is not new by itself.

The proposed contribution is the simultaneous polynomial realization: fixed finite mode count, degree at most ten in ladder operators, an elementary known vacuum ground state, an exact known gap, compact resolvent, trace-class Gibbs operators at all positive temperatures, and an exact classification by every c.e. degree. The robust input-family theorem and the failure of an effective regularization modulus are additional deductions. Targeted literature searches did not locate this exact combined statement. That is evidence for a candidate new consequence, not a priority certification or evidence that it resolves a recognized open problem independently of the source theorem.

No complete Lean proof of these new operator-theoretic and computability conclusions was constructed or checked in this review. The source's formalization status cannot be inherited by new deductions. The proof checks above are mathematical reasoning checks. Any supplied executable examples or arithmetic tests should be described with their actual scope.

**Review conclusion:** The stated deductions are mathematically coherent under the accepted single-fold source theorem, with the compilation, selector, spectral, trace, computability, and perturbation steps checked as above. The source's existential numerical limitation and the distinction between bounded-operator robustness and coefficient robustness must remain visible in the deliverable. The result should be presented as a proved source-relative theorem and a candidate original extension, with breakthrough status and publication priority left unclaimed.

## Primary bibliography reviewed

1. OpenAI, *Single-fold Diophantine representations* (September 24, 2026), pinned main source: <https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Single-fold-Diophantine-representations-September-24-2026/build/main.tex>. Pinned consequences: <https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Single-fold-Diophantine-representations-September-24-2026/build/consequences.tex>.
2. Tien D. Kieu, *Reply to Andrew Hodges*, arXiv:quant-ph/0602214v2 (2006), printed p. 4, discussion of single-fold representations and degeneracy: <https://arxiv.org/pdf/quant-ph/0602214>.
3. Ulysse Chabaud, Michael Joseph, Saeed Mehraban, and Arsalan Motamedi, *Bosonic Quantum Computational Complexity*, ITCS 2025, LIPIcs 325, Article 33: <https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ITCS.2025.33>. Full journal version: *Quantum* 10, 2110 (2026), <https://doi.org/10.22331/q-2026-05-20-2110>; <https://arxiv.org/abs/2410.04274>.
4. Kohtaro Tadaki, *A statistical mechanical interpretation of algorithmic information theory*, arXiv:0801.4194 (2008): <https://arxiv.org/abs/0801.4194>. Later survey, *Algorithmic information theory and its statistical mechanical interpretation*, *Sugaku Expositions* 33 (2020), 1-29: <https://doi.org/10.1090/suga/446>.
5. John C. Baez and Mike Stay, *Algorithmic Thermodynamics*, arXiv:1010.2067; *Mathematical Structures in Computer Science* (published online 2012): <https://arxiv.org/abs/1010.2067> and <https://www.cambridge.org/core/journals/mathematical-structures-in-computer-science/article/abs/algorithmic-thermodynamics/93D198D57A1622C0A7895D491FFCB3C1>.
