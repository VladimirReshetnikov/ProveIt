# Literature and source audit

Audit date: 30 November 2026 (America/Los_Angeles). This is a targeted research check, not a certification of priority or an exhaustive bibliography.

## Scope of the proposed contribution

The manuscript combines the following properties in one family with a fixed finite number of bosonic modes: an integer polynomial in number operators of degree at most five; a unique known vacuum ground state and exact gap one; compact resolvent; a finite partition function at every positive inverse temperature; and realization of every computably enumerable Turing degree by the partition function and vacuum probability at every positive computable inverse temperature. The parameter selecting the computably enumerable set changes coefficients, not the number of modes. In the noncomputable cases, a positive computable coefficient multiplying the total number operator restores computability of the partition function, while convergence as that coefficient tends to zero has no computable modulus.

The search did not locate this exact conjunction. This observation supports treating the construction as a candidate new synthesis and strengthening. It does **not** establish that it is the first such result, or certify its significance as a mathematical breakthrough. The ordinary weighted enumerable-sum mechanism, the use of Diophantine equations in bosonic spectra, and noncomputable partition functions all have substantial prior literature.

## Closest primary sources and overlaps

| Source | Established overlap | Distinction of the present construction |
| --- | --- | --- |
| [Kieu (2004)](https://doi.org/10.1098/rspa.2003.1266), also [arXiv:quant-ph/0111063](https://arxiv.org/abs/quant-ph/0111063) | Encodes Diophantine solvability by evaluating a polynomial in number operators, usually through its square. | The present result concerns exact computability degrees of finite-temperature traces while the ground state and gap are already known. It does not rely on the proposed physical hypercomputation procedure. |
| [Chabaud, Joseph, Mehraban and Motamedi (2026)](https://doi.org/10.22331/q-2026-05-20-2110), [arXiv:2410.04274v3](https://arxiv.org/abs/2410.04274v3), Section 5.2.3, Theorem 5.6 | Establishes undecidability for ground-energy questions for bounded-degree polynomial bosonic Hamiltonians. Their proof also uses Diophantine encodings and finitely many modes. | The present theorem fixes elementary spectral information and locates the noncomputability in the normalization of a trace-class Gibbs operator. Number-operator degree five corresponds to quadrature degree at most ten; this is not a claim to improve their degree-eight ground-energy bound. |
| [Tadaki (2002)](https://doi.org/10.14492/hokmj/1350911778), [arXiv:nlin/0212001](https://arxiv.org/abs/nlin/0212001) | Generalized halting probabilities provide noncomputable positive weighted sums, including temperature-like parameters and partial randomness. | The new work supplies a finite polynomial Hamiltonian realization with specified spectral and analytic properties. It does not claim the weighted-sum principle itself is new. |
| [Baez and Stay (2012)](https://doi.org/10.1017/S0960129511000521), [full author manuscript](https://arxiv.org/html/1010.2067v2), especially Section 4.5 | Studies partition functions on halting programs and both computable and noncomputable parameter regimes. A positive runtime penalty can restore computability. | The present construction implements related behavior in a fixed finite-mode polynomial Hamiltonian and determines the exact enumerable degree for every computable positive temperature. Computability-restoring regularization is not claimed as a new abstract phenomenon. |
| [Smith (2006)](https://doi.org/10.1016/j.amc.2005.09.078), [author manuscript](https://www.rangevoting.org/WarrenSmithPages/homepage/kieubust.pdf), Theorems 3 and 4 | Proves uncomputability of ground-energy tasks in finite products of Fock spaces and discusses noncomputable cooling/convergence bounds. | The present proof establishes a particular finite-temperature trace result and coefficient regularization. It does not claim to originate noncomputability in bosonic thermal questions or cooling. |
| [Calude and Tadaki (2013)](https://doi.org/10.1007/978-3-642-39074-6_6), [arXiv:1303.5502](https://arxiv.org/abs/1303.5502), Theorem 7 and Conjecture 8 | Studies spectral representations of computable sets and proposes a representation problem for all enumerable sets. | The present result realizes enumerable degrees through thermal normalization. It does not claim to settle their spectral-representation conjecture as stated. |
| [Cubitt, Pérez-García and Wolf (2015)](https://doi.org/10.1038/nature16059) | Establishes undecidability of the spectral gap in two-dimensional quantum spin systems. | Their setting has bounded local dimension and a thermodynamic limit. Here there are finitely many modes, unbounded occupation numbers, and a prescribed gap. The theorem does not resolve finite-temperature undecidability questions for bounded-local-dimension spin lattices. |

## Search questions and coverage

Web searches combined the terms *noncomputable/uncomputable partition function*, *finite bosonic modes*, *polynomial Hamiltonian*, *Diophantine*, *Gibbs state*, *compact resolvent*, *halting*, and *finite temperature*. Representative literal queries included:

- `"partition function" "noncomputable" Hamiltonian`
- `"polynomial Hamiltonian" "partition function" undecidable`
- `"finite temperature" "undecidable" bosonic`
- `"compact resolvent" "computable" "trace"`
- `"Gibbs state" "noncomputable"`
- `"partition function" "halting" "oscillator"`
- `"fixed" "Hamiltonian" "noncomputable" partition function`
- `Kieu thermal state partition function Hilbert tenth`
- `Chabaud undecidability bosonic Hamiltonians polynomial degree thermal partition function`
- `"algorithmic thermodynamics" Baez Stay Tadaki partition`

These were supplemented by author/title searches, publisher bibliographic records, and reading the relevant portions of the primary manuscripts above. Search indexing, terminology differences, unpublished work, and unexamined literature remain possible sources of overlap. No claim of exhaustive citation coverage is made.

## Imported theorem and reproducibility limits

The main imported arithmetic result is OpenAI, *Single-fold Diophantine representations*, dated 24 September 2026, from repository revision `3344da59991ed94f9ba711217b29c1d760badfa6`, family 242. Exact relevant paths are:

- [`preprints/Single-fold-Diophantine-representations-September-24-2026/build/main.tex`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Single-fold-Diophantine-representations-September-24-2026/build/main.tex): theorem statement and explicit qualification that arithmetic constants are not numerically specified.
- [`preprints/Single-fold-Diophantine-representations-September-24-2026/build/consequences.tex`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Single-fold-Diophantine-representations-September-24-2026/build/consequences.tex): explanation of specialization after hard-coding one fixed finite polynomial.
- [`lean/OAI/NumberTheory/SingleFold/Main.lean`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/NumberTheory/SingleFold/Main.lean): actual solution entry point, importing `OAI.NumberTheory.SingleFold.RecursiveEnumeration`.
- [`lean/ComparatorChallenges/SingleFold.lean`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SingleFold.lean): comparator statement; its placeholder proof is intentional and must not be confused with the solution module.

The work in this archive treats the source single-fold representation theorem as an imported mathematical result. The repository's transitive Lean proof was **not independently rebuilt** during this task, and the new Gibbs theorem is not presented as a Lean-checked theorem.

The source supplies existence of the finite integer polynomial without numerical values for all its coefficients. Accordingly, the universal Hamiltonian and fixed finite number of modes are existentially specified. The compiler and concrete small examples in this archive validate the polynomial transformation once an input polynomial is supplied; they do not numerically instantiate the entire universal single-fold polynomial or decide a noncomputable set. The degree bound and the rest of the construction are proved symbolically.

The theorem concerns computability in an ideal mathematical model. No physical construction, finite-resource method for solving the halting problem, or experimental hypercomputer is asserted.
