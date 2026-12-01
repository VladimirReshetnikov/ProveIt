# Novelty audit: subexponential approximation of quantum energy densities

Audit date: 2026-12-01. This note records a targeted literature search, not an exhaustive priority determination. All repository counting claims are accepted as instructed by the user. The mathematical correctness of the proposed reduction is assessed separately in the manuscript and its proof review.

## Candidate contribution and assessment

The proposed contribution is a deterministic classical algorithm for arbitrary bounded-degree, bounded-norm, fixed-locality qubit Hamiltonians, with no geometric, commutativity, or stoquasticity restriction. It encloses the ground energy in a certified interval of width `epsilon*n`, and estimates the free energy at specified inverse temperature to comparable extensive accuracy, by combining local imaginary-time product estimates with exact counting. The final ground-energy headline is a vanishing energy-density error `epsilon = (log n)^(-a)` for every fixed `0 < a < 1/2`, while retaining `poly(B)*2^{o(n)}` running time for binary input length `B`. At every fixed positive inverse temperature, free-energy density error `(log n)^(-a)` is attained for **every fixed `a > 0`** in the same subexponential sense. The higher-order extension is proved in `research/openai/higher_order_trotter.tex` and stated in `research/manuscript_front.tex`.

The ground-energy algorithm additionally outputs a compact rational tensor description of a positive density operator `sigma`, with exact rational normalization and exactly computed variational energy `Tr(H sigma)=U`, where `U` is the certified upper endpoint. This is a useful constructive part of the theorem. It is a classical description of a low-energy state and does not promise efficient physical preparation of that state.

For each fixed even product-formula order `2p`, the exponential parameter is `S = O(n*epsilon^(-1-1/(2p))*(1+log(1/epsilon)))`, followed by the source factor `2^{O(S/sqrt(log(2+S)))}`. Ground-energy precision `(log n)^(-a)` is subexponential whenever `a*(1+1/(2p)) < 1/2`; for any `a < 1/2`, choosing a fixed integer `p > a/(1-2a)` suffices. At fixed positive inverse temperature, the free-energy parameter has only `epsilon^(-1/(2p))` growth, so a fixed integer `p > a` suffices for any fixed `a > 0`. These are fixed-order assertions; the proof does not require a product-formula order growing with `n`.

I found no prior statement of this complete theorem in the supplied incoming corpus, the two recent quantum-circuit consequences of the new counting claims, the recent weighted-counting extension, or targeted web searches. The result is therefore a **plausibly new algorithmic consequence of the accepted source theorem**. That is the strongest defensible priority language from this audit. Do not call the underlying counting transfer, sparse quantum-circuit contraction, or imaginary-time product-formula technique new.

The substantive point is the combination of arbitrary bounded-degree interaction graphs, noncommuting local terms, deterministic classical subexponential time, vanishing energy-density error, and an explicit variational-state description with exactly evaluated energy. The precision restriction matters: this is not an exact ground-state algorithm or an algorithm at the usual inverse-polynomial total-energy precision of the Local Hamiltonian decision problem.

## Closest recent consequences of the counting claims

### Gheorghiu and Gupte: sparse quantum sampling

Alexandru Gheorghiu and Aparna Gupte, *Subexponential-Time Classical Sampling of Quantum Circuits from Not ETH*, Hexagon 2611.01287v1, public announcement 2026-11-03 and Hexagon release 2026-11-29.

- Record: <https://hexagonmath.org/2611.01287v1>
- Full paper: <https://hexagonmath.org/pdf/2611.01287v1>

This paper obtains exact classical sampling for linear-size circuits from fixed finite algebraic gate sets, and for a larger class with sparse Hadamard gates and many diagonal gates. It explicitly uses Feynman path sums and the new counting results. The 13-page full paper contains no matches for “Hamiltonian,” “Trotter,” or “thermal.” It is an essential citation for the counting-to-quantum transfer, but it does not state the energy-density theorem under consideration.

### Tulsyan: exact sparse circuit amplitudes

Vaibhav Tulsyan, *Exact amplitudes of sparse quantum circuits in subexponential time, assuming the new #SAT algorithms*, Hexagon 2611.00090v1, 2026-11-04.

- Record: <https://hexagonmath.org/2611.00090v1>
- Full paper: <https://hexagonmath.org/pdf/2611.00090v1>

This gives exact Clifford+T amplitudes in time `2^{O(G/sqrt(log G))}` for `G` two-qubit gates in arbitrary connectivity, with stated input-size conditions. It also describes marginal and sampling consequences. Its full paper does not contain “Trotter”; “Hamiltonian” appears in the separate graph-theoretic phrase “Hamiltonian cycles,” not as a local quantum Hamiltonian application. Cite it for the existing sparse-circuit contraction consequence. The manuscript's proposed contribution must begin after this established step.

### Bhattacharjee: classical weighted counting and statistical mechanics

Deep Bhattacharjee, *Subexponential Weighted Counting and Exact Optimisation*, Hexagon 2610.00594v1, 2026-10-29.

- Record: <https://hexagonmath.org/2610.00594v1>
- Full paper: <https://hexagonmath.org/pdf/2610.00594v1>
- Artifact repository: <https://github.com/creelie/eCon>

This extends the OpenAI counting method to commutative rational algebras and derives many classical optimization and counting consequences. Theorem 6.18 covers density of states of classical Ising and Potts models on bounded-degree graphs; ground states and partition functions follow. The full 50-page paper has no match for “Hamiltonian.” The only “quantum” match is a bibliography entry. Do not claim the weighted classical partition-function consequence as new. The proposed work extends the application to genuinely noncommuting Hamiltonians, where a controlled imaginary-time reduction is necessary.

## Closest established Hamiltonian algorithms

### Extensive-error estimation for arbitrary local Hamiltonians

Harry Buhrman, Sevag Gharibian, Zeph Landau, François Le Gall, Norbert Schuch, and Suguru Tamaki, *Beating the Natural Grover Bound for Low-Energy Estimation and State Preparation*, Physical Review Letters 135, 030601 (2025), DOI 10.1103/29qw-bssx.

- Publisher: <https://journals.aps.org/prl/abstract/10.1103/29qw-bssx>
- Preprint: <https://arxiv.org/abs/2407.03073>

This handles arbitrary interaction geometry and additive error proportional to total interaction strength. Its quantum algorithms beat the standard Grover exponent by a constant amount. The classical comparison, restated in Remark 3 of the CCC 2026 paper below, is `2^{n(1-Omega(delta/M))}`, where `delta` is total additive error and `M` total interaction strength. For fixed energy-density accuracy this remains exponential with a positive linear exponent. The proposed subexponential result is asymptotically stronger in its bounded-degree domain, assuming the source counting theorem. It does not improve the unconditional status or practical constants of this prior work.

### Dense and structurally restricted approximation schemes

Thiago Bergamaschi, *Improved Product-State Approximation Algorithms for Quantum Local Hamiltonians*, ICALP 2023, DOI 10.4230/LIPIcs.ICALP.2023.20.

- Paper: <https://drops.dagstuhl.de/storage/00lipics/lipics-vol261-icalp2023/LIPIcs.ICALP.2023.20/LIPIcs.ICALP.2023.20.pdf>
- Preprint: <https://arxiv.org/abs/2210.08680>

This develops approximation algorithms for energy and free energy using density and graph structure, including dense instances, low threshold rank, and excluded-minor settings. Such guarantees do not provide arbitrary prescribed vanishing energy-density error on all bounded-degree graphs, which may be expanders. The proposed result should emphasize arbitrary bounded-degree topology rather than compare only to one-dimensional or planar algorithms.

### High-temperature partition functions

Ryan L. Mann and Tyler Helmuth, *Efficient Algorithms for Approximating Quantum Partition Functions*, Journal of Mathematical Physics 62, 022201 (2021), DOI 10.1063/5.0013689.

- Publisher: <https://doi.org/10.1063/5.0013689>
- Preprint: <https://arxiv.org/abs/2004.11568>
- Author's account: <https://ryanmann.org/posts/5/efficient-algorithms-for-approximating-quantum-partition-functions>

This establishes polynomial-time approximation of quantum partition functions in a sufficiently high-temperature regime through cluster expansions. The author's account also distinguishes earlier quasi-polynomial and polynomial high-temperature results. This is complementary: the proposed theorem treats every fixed inverse temperature, without a high-temperature restriction, but spends subexponential rather than polynomial time and controls extensive logarithmic error rather than promising a fixed relative error in the partition function.

Aram Harrow, Saeed Mehraban, and Mehdi Soleimanifar, *Classical algorithms, correlation decay, and complex zeros of partition functions of quantum many-body systems*, STOC 2020.

- Preprint: <https://arxiv.org/abs/1910.09071>
- Institutional primary record: <https://authors.library.caltech.edu/records/zjp2n-pdy32>

This is another important predecessor for classical quantum-partition-function algorithms, with high-temperature or special-model hypotheses. It should not be described as covering arbitrary fixed-temperature general Hamiltonians.

### Recent restricted-model results

Two late-2026 records found during the search are relevant context but do not appear to overlap the candidate theorem:

1. Matthew B. Hastings and Alexander Schmidhuber, *On the Complexity of Redundancy-Free Quantum Hamiltonians*, arXiv:2610.03697, 2026-10-02: <https://arxiv.org/abs/2610.03697>. Its primary search record describes restricted Pauli Hamiltonians and tractability controlled by a high-temperature parameter involving anticommutation degree. It is not an arbitrary-temperature algorithm for general bounded-degree local Hamiltonians. The arXiv page could not be fetched in this audit; do not use it for finer claims without further retrieval.
2. Atsuya Hasegawa, Jonas Kamminga, François Le Gall, and Suguru Tamaki, *Degree Balance as a Fine-Grained Complexity Boundary for Quantum SAT*, arXiv:2609.36464, 2026-09-29: <https://arxiv.org/abs/2609.36464>. Its primary search record describes improved exponential algorithms under frustration-free and approximate-regularity assumptions, not `2^{o(n)}` general energy-density estimation. The page could not be fetched; the same citation caution applies.

## Product-formula precedent: what is already known

Andrew M. Childs, Yuan Su, Minh C. Tran, Nathan Wiebe, and Shuchen Zhu, *Theory of Trotter Error with Commutator Scaling*, Physical Review X 11, 011020 (2021), arXiv:1912.08854.

- Author-hosted enhanced full paper: <https://yuansu.me/publication/trotter_error/trotter_error.pdf>
- Preprint: <https://arxiv.org/abs/1912.08854>

Section 4.3, printed pages 32–34, Lemma 14 and equations (104)–(114), explicitly treats imaginary-time symmetric products, multiplicative errors, and spectral/partition-function comparisons. Its displayed bounds include global-norm exponential factors and a sufficient Trotter number at least proportional to the system size. Thus the broad spectral strategy is established. The proposed elementary local proof provides the particular uniform extensive-error estimate needed for the reduction, now at every fixed even order; it should be presented as a self-contained technical ingredient, without a claim to be the first imaginary-time multiplicative or spectral product-formula estimate. A local refinement may itself have precedents outside this limited search.

## Precision and complexity distinctions that must survive the final wording

Nai-Hui Chia, Atsuya Hasegawa, François Le Gall, and Yu-Ching Shen, *Fine-Grained Complexity for Quantum Problems from Size-Preserving Circuit-To-Hamiltonian Constructions*, CCC 2026, DOI 10.4230/LIPIcs.CCC.2026.12.

- Full primary HTML: <https://drops.dagstuhl.de/storage/00lipics/lipics-vol383-ccc2026/html/LIPIcs.CCC.2026.12/LIPIcs.CCC.2026.12.html>
- Preprint: <https://arxiv.org/abs/2602.14379>

This studies fixed-locality lower bounds under SETH/QSETH, including constant total additive energy error and constant relative partition-function error. Remark 3 explains the relation to extensive-error upper bounds. The candidate theorem has a different accuracy scale: additive `n/(log n)^a` still diverges as a total energy error, despite giving vanishing error per qubit. Its partition-function guarantee corresponds to an error bound on `log Z`, not a constant multiplicative approximation to `Z`. The new theorem does supply a compact tensor description of a low-energy density operator and evaluates its variational energy exactly. It does not supply efficient physical preparation, exact ground-state preparation, or a quantum-state sampling procedure. It yields no conclusion about QMA equality or quantum PCP.

## Search scope and negative results

The parent extracted all relevant text from the 88 ZIP archives present in the user's ProveIt incoming folder at the inspected revision. The supplied quantum files concern other directions; a corpus search and abstract review did not reveal the candidate energy-density theorem. The search also examined the ETH discussion community announcement page:

<https://ethdiscussion.blog/2026/11/01/announce-your-results/>

The retrieved page contains the Gheorghiu–Gupte announcement of quantum circuit sampling. A full-page search returned no “Hamiltonian” match. This is evidence about the retrieved page, not a guarantee about all community discussions.

Web search used the stronger search system for the recent/priority-sensitive queries, including the following exact or near-exact strings. Date filters of 90–180 days were used for new consequences; older algorithmic literature was searched without that restriction.

- `"local Hamiltonian" "#SAT" "subexponential"`
- `"free energy" "ETH" "subexponential"`
- `"partition function" "Not ETH"`
- `"Hamiltonian" "subexponential" "free energy"`
- `"quantum" "partition function" "#SAT"`
- `"Not ETH" "Hamiltonian"`
- `"ground state energy" "subexponential" "classical" algorithm`
- `"subexponential" "energy density" quantum`
- `"local Hamiltonian" "counting" "ETH" 2026`
- `"free energy" "counting" "ETH" 2026`
- `site:hexagonmath.org quantum Hamiltonian partition Trotter`
- `site:hexagonmath.org "Hamiltonian" "ground" "subexponential"`
- `quantum local Hamiltonian subexponential algorithm free energy additive error bounded degree noncommuting #ETH`
- `classical algorithm quantum Hamiltonian free energy arbitrary temperature bounded degree Trotter exponential n approximation`
- `ETH false subexponential quantum local Hamiltonian additive approximation partition function`
- `"Subexponential Weighted Counting and Exact Optimisation"`
- `"Childs" "imaginary-time" "product formula" relative error`
- `"Theory of Trotter Error" "imaginary" "multiplicative"`
- `site:ethdiscussion.blog Hamiltonian quantum partition`

Search engines sometimes return eigenstate-thermalization results for “ETH”; those results were not mistaken for exponential-time-hypothesis consequences. Recent records were checked for their actual publication or announcement dates. Source records and full texts were distinguished throughout.

## Recommended manuscript language

“Assuming the exact counting theorem from the supplied repository, we prove a deterministic subexponential-time approximation theorem for the energy density of arbitrary bounded-degree local quantum Hamiltonians. The ground-energy density error can be `(log n)^(-a)` for every fixed `0<a<1/2`; fixed-temperature free-energy density admits this precision for every fixed `a>0`. The algorithm also produces a compact rational tensor description of a low-energy state and computes its variational energy exactly. The proof combines established counting and imaginary-time ideas with uniform extensive estimates at every fixed even product-formula order. These complete guarantees do not appear in the closest recent counting-to-quantum papers that we located. We regard the result as a candidate new consequence; the literature search does not certify priority.”

## Final statement audit

The front matter in `research/manuscript_front.tex` clearly identifies the accepted source theorem, distinguishes the new derivation from Lean verification, acknowledges the closest quantum-circuit/counting precedents, and reserves priority and the word “breakthrough” for independent assessment. This appropriately describes the significance without presenting an unreviewed result as an established community breakthrough.

The theorem's constructive clause `Tr(H sigma)=U` is stronger than merely returning a numerical estimate and is supported by the explicit positive tensor-state construction in the manuscript. State this affirmatively, while keeping the physical-preparation limitation. To prevent an unintended suggestion of entrywise nonnegative tensor entries, prefer “a rational tensor description of a positive density operator” over “a positive rational tensor description.” The abstract's exponent range should read `0<a<1/2`, matching the named vanishing-error corollary.

The dependence on the source theorem should be stated once clearly. The user's instruction permits using it as a theorem within this task. It does not justify describing a new, unreviewed derivation as formally verified, independently peer reviewed, or an established named breakthrough.
