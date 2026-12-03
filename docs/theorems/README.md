# Theorems

This directory collects theorem statements from research that ProveIt has not
yet checked or formalized:

- [`packages/`](packages/) holds 393 research packages as delivered,
  grouped by subject as `packages/<category>/<package>/`. The categories are
  those of [`web/`](web/README.md), which come from the subject sections of
  OpenAI's manuscript overview. Each package was filed by the subject of its
  main paper; a package with several papers is filed under its first. The two
  largest categories, theoretical computer science and number theory, are
  further split into topical subcategories, as
  `packages/<category>/<subcategory>/<package>/`. Each
  package was a `.zip` archive. The archive's single top-level wrapper
  directory, where it had one, was dropped, and nothing else was changed except
  that checksum lists were removed. A package usually holds a LaTeX paper, its
  PDF, a delivery README, verification code and recorded outputs.
- [`RESULTS.md`](RESULTS.md) lists the results proved in those packages, with
  full statements. The rest of this file explains that list.
- Delivered documents whose main contribution is a data structure design are
  kept separately, in [`docs/design/`](../design/README.md). They are not
  listed here or in `RESULTS.md`.
- [`audits/`](audits/) holds audits of specific package claims, with their
  verification scripts. At present it has one:
  [`2026-12-03-rotation-orbit-ramsey.md`](audits/2026-12-03-rotation-orbit-ramsey.md)
  settled a contradiction between two Euclidean Ramsey packages. The
  package found wrong has since been corrected to its valid two-phase
  results.
- [`web/`](web/README.md) catalogs main results published in public
  repositories by Anthropic, OpenAI and AxiomMath. Results are grouped by
  vendor, then by category, with natural-language statements and Lean
  declarations in separate files. [`web/README.md`](web/README.md) describes
  the layout.
- [`highlights.pdf`](highlights.pdf), from [`highlights.tex`](highlights.tex),
  is a 34-page review titled *Most consequential results in the ProveIt
  theorem catalog*. It selects 60 entries from the catalog when it had 122
  packages, and profiles each one with its result, why it matters, its scope
  and its formalization status:
  - Part A: 15 first-priority results with the broadest consequences;
  - Part B: 35 major results, grouped by subject;
  - Part C: 10 contributions from the research packages.

  The review screened the whole catalog and read the selected candidates'
  statements in detail. It did not check the proofs.
- [`proveit_consequential_results.pdf`](proveit_consequential_results.pdf),
  from [`proveit_consequential_results.tex`](proveit_consequential_results.tex),
  is a 43-page companion review titled *Most consequential results in the
  ProveIt research packages*. It covers the research packages only, not the
  `web/` catalog. Its second edition (3 December 2026) is based on the
  snapshot with 377 packages and selects 55 result families:
  - Part A: 16 first-priority results;
  - Part B: 39 further major results.

  The first edition chose 40 families from 205 packages. The second adds
  A13–A16 and B29–B39 from the packages delivered since, and appends dated
  update paragraphs to 13 earlier profiles. It also records an inconsistency
  between two Euclidean Ramsey packages.

  Each profile gives the result, its consequences, its essential hypotheses
  and links to the sources. Results imported from `web/` appear only as
  hypotheses. Like the highlights, it reviews statements and scope, not
  proofs.
- Two further catalogs in `web/` survey results deposited on
  [Hexagon](https://hexagonmath.org), a deposit platform that states it does
  not peer-review its papers:
  - [`web/hexagon_catalog.pdf`](web/hexagon_catalog.pdf), from
    [`web/hexagon_catalog.tex`](web/hexagon_catalog.tex), is a 43-page
    catalog titled *Important Mathematics and Computer Science on Hexagon*.
    It has 50 principal profiles on three reading paths (number theory,
    algebra and arithmetic geometry; computer science and quantum
    information; analysis, geometry and probability), plus 21 further
    results and 4
    context entries.
  - [`web/hexagon_complexity_catalog.pdf`](web/hexagon_complexity_catalog.pdf),
    from [`web/hexagon_complexity_catalog.tex`](web/hexagon_complexity_catalog.tex),
    is a 24-page catalog titled *A Catalog of Important Asymptotic Complexity
    Results on Hexagon*, with 30 detailed entries across 5 subject areas.

  Both are dated 2 December 2026. They assess the significance and scope of
  the reported results, and each entry states the deposit's own verification
  evidence. They do not certify the proofs.

"Proved" below means only that the package's paper contains a proof; it does
not mean the proof has been reviewed.

## What RESULTS.md lists

Every `theorem`, `proposition` and `corollary` environment in the packages'
LaTeX sources (2630 statements) appears in [`RESULTS.md`](RESULTS.md),
in document order and with its full statement. Lemmas, definitions, remarks,
examples and assumptions are not listed; the line under each paper counts
them.

- 2513 results have a proof in their paper.
- 5 are cited in their paper without a proof there.
- 112 are imported inputs: published or upstream results that a package
  assumes rather than proves, such as the "OpenAI family N" theorems. They are
  listed in full, under "Stated in the paper but not proved there", because the
  package's other results depend on them. Each package heading names its
  imported inputs.

A proof was found mechanically when a `proof` environment follows the
statement or names its label (2068 results). The other 450 results
were checked by reading the paper. That check also recorded whether the proof
uses one of the package's imported inputs, and it did for 344 of them. A
note under the result names the input.

The mechanically matched proofs were not checked for imported inputs. A
result without a note can still depend on its package's imported inputs, and
many packages' main theorems do. Each package's delivery README states the
package's own assumptions.

### How the statements were produced

The statements were extracted mechanically from the LaTeX sources:

- The papers' own `\newcommand`, `\def` and `\DeclareMathOperator` macros are
  expanded.
- Inline mathematics is written as `` $`…`$ `` and displayed mathematics as a
  `math` block, so Markdown does not reinterpret formulas.
- Multi-line displays use `aligned` or `gathered`.
- A few constructs are written in equivalent forms: `\operatorname{X}` as
  `\mathop{\mathrm{X}}`, `<` and `>` as `\lt` and `\gt`, and `\{`, `\}`
  as `\lbrace`, `\rbrace`.
- A cross-reference appears as its LaTeX label in brackets, such as
  `[thm:main]`, and a citation as its BibTeX key.
- Theorem numbers are not reproduced, because they depend on the LaTeX run.
  Each statement is identified by its environment name, its optional title and
  its label instead.

A statement is the text of its environment only. Notation it uses, defined in
the paper's surrounding text, is not repeated here. The paper's PDF is the
authoritative rendering.

## Packages

### Number theory

Directory: [`packages/number-theory/`](packages/number-theory/). 82 packages in 5 subcategories.

#### Diophantine undecidability and rational points

Directory: [`packages/number-theory/diophantine-undecidability-and-rational-points/`](packages/number-theory/diophantine-undecidability-and-rational-points/). 25 packages.

| Package | Paper | Results |
| --- | --- | ---: |
| [ai_math_research_extensions_2026-12-01](RESULTS.md#ai_math_research_extensions_2026-12-01) | Rational-point universality on nearly round algebraic spheres — An explicit degree-eight construction and its undecidability consequences / Superlinear gate lower bounds for exact and exponentially accurate quantum circuits | 7 |
| [algebraic_spheres_degree12](RESULTS.md#algebraic_spheres_degree12) | Undecidability of the Hasse principle on smooth algebraic spheres of degree twelve | 5 |
| [cubic_plane_universality_2026-12-02](RESULTS.md#cubic_plane_universality_2026-12-02) | Universal extension schemes of planes on smooth cubics — A sharp degree-three threshold for rational maximality and local–global undecidability | 4 |
| [diophantine_geometry](RESULTS.md#diophantine_geometry) | Diophantine undecidability on smooth, everywhere locally soluble hypersurfaces — Point-preserving degree-eight and degree-five normal forms | 11 |
| [diophantine_universality_smooth_quartics](RESULTS.md#diophantine_universality_smooth_quartics) | Diophantine Universality on Smooth Quartics Finite integral-point undecidability beyond local and Brauer–Manin obstructions | 6 |
| [effective_fields_undecidable_lattices](RESULTS.md#effective_fields_undecidable_lattices) | Effective Fields with Undecidable Intermediate-Field Lattice Realization — A fixed totally real base, effective Northcott property, and halting-complete witness bounds | 4 |
| [elliptic_lifting](RESULTS.md#elliptic_lifting) | Universal rational-point lifting through smooth octic hypersurfaces — Undecidability despite trivial real topology and surjective local projections | 7 |
| [finite_integral_points_noncomputable](RESULTS.md#finite_integral_points_noncomputable) | Finite Integral Point Sets of Noncomputable Size — A smooth geometrically rational family with weak approximation and local integral sections | 12 |
| [injective_polynomial_research](RESULTS.md#injective_polynomial_research) | Polynomial injections with undecidable images — Single-fold universality, efficient inversion off powers, and noncomputable inverse growth | 10 |
| [local_global_undecidability](RESULTS.md#local_global_undecidability) | Undecidable rational points on everywhere locally soluble smooth quadratic complete intersections | 5 |
| [mathematical_research_notes](RESULTS.md#mathematical_research_notes) | Infinitely many integral points on smooth quartics and orbit intersections with Veronese varieties / A degree-three threshold for connected correlations of stationary Gaussian squares / Which splitting laws are independent of Lucas ranks? / The exponent of many-color Ramsey multiplicity | 12 |
| [octic_fractal_complexity](RESULTS.md#octic_fractal_complexity) | Fractal dimensions and analytical-hierarchy hardness on nearly round algebraic spheres — An exact dimension spectrum and a zero-dimensional countability barrier | 3 |
| [octic_hasse_and_fractal_closures](RESULTS.md#octic_hasse_and_fractal_closures) | Undecidable Hasse principles and fractal rational-point closures on nearly round algebraic spheres of degree eight | 8 |
| [octic_spheres_research](RESULTS.md#octic_spheres_research) | Undecidable Hasse principles on nearly round smooth algebraic spheres of degree eight — Compact rational universality with index one | 3 |
| [quartic_integral_points](RESULTS.md#quartic_integral_points) | Universal integral-point complexity on smooth quartics with weak approximation — Finite fibers, noncomputable bounds, and $`\Sigma^0_2`$\-complete finiteness | 4 |
| [rational_isolation_research](RESULTS.md#rational_isolation_research) | The second jump at a rational point — Exact distance spectra, undecidable perfectness, and noncomputable isolation radii on smooth nearly round octics | 7 |
| [rational_lines_undecidability](RESULTS.md#rational_lines_undecidability) | Locally ubiquitous lines, globally undecidable lines — Quartic graphs isomorphic to affine space and a rigid octic refinement | 4 |
| [rational_point_universality](RESULTS.md#rational_point_universality) | Rational-point universality on smooth, everywhere locally soluble affine hypersurfaces — Degree eight, contractible real locus, and integral points everywhere locally | 5 |
| [rational_point_universality_2](RESULTS.md#rational_point_universality_2) | Effective universality of rational and integral points on smooth affine schemes with everywhere good reduction | 9 |
| [smooth_diophantine_undecidability](RESULTS.md#smooth_diophantine_undecidability) | Undecidability with finite integral loci on smooth rational schemes — Universal arithmetic behind everywhere soluble local projections | 4 |
| [smooth_integral_undecidability](RESULTS.md#smooth_integral_undecidability) | Undecidable finite integral-point sets on smooth rational quintic hypersurfaces | 4 |
| [smooth_quartic_universality](RESULTS.md#smooth_quartic_universality) | Computational universality in locally soluble, smooth geometrically rational quartics — Single-fold witnesses, finite integral fibers, and noncomputable counting | 6 |
| [sparse_rational_points](RESULTS.md#sparse_rational_points) | Parsimonious smoothification of rational Diophantine problems — Undecidability for sparse quadratic complete intersections with surjective local projections | 4 |
| [totally_real_cubic_splitting](RESULTS.md#totally_real_cubic_splitting) | Undecidable Totally Real Cubic Splitting — Smooth sparse quadratic complete intersections with everywhere integral local splitting | 4 |
| [undecidable_polynomial_inversion](RESULTS.md#undecidable_polynomial_inversion) | Undecidable inversion of injective birational polynomial maps — Degree-five nonnegative self-maps, degree-three signed maps, and universal scalar polynomial injections | 6 |

#### Class numbers and L-functions

Directory: [`packages/number-theory/class-numbers-and-l-functions/`](packages/number-theory/class-numbers-and-l-functions/). 14 packages.

| Package | Paper | Results |
| --- | --- | ---: |
| [artin-real-cm](RESULTS.md#artin-real-cm) | The Riemann hypothesis for Artin $`L`$-functions cut out by totally real and CM fields | 12 |
| [class_group_certificates_2026-12-02](RESULTS.md#class_group_certificates_2026-12-02) | Class groups of imaginary quadratic fields without a generating set, II: — genus theory in the injectivity test, certificates, and discrete logarithms | 4 |
| [class_group_structure_2026-12-02](RESULTS.md#class_group_structure_2026-12-02) | The class group of an imaginary quadratic field without a generating set in the proof of correctness | 3 |
| [class_numbers_2026-12-02](RESULTS.md#class_numbers_2026-12-02) | Class numbers of imaginary quadratic fields from one Dirichlet $`L`$\-function: — the Shanks–Lenstra $`d^{1/5}`$ method without the extra Riemann hypotheses | 2 |
| [common_discriminant_research](RESULTS.md#common_discriminant_research) | Common fundamental discriminants from three independent elliptic points and nonabelian unramified towers | 4 |
| [cubic_class_number_clusters](RESULTS.md#cubic_class_number_clusters) | Arbitrary class-number contrasts in clusters of almost identical totally real cubic fields — Explicit fundamental units, disjoint ramification, and a smooth full-support joint law | 4 |
| [erd_class_numbers_2026-12-01](RESULTS.md#erd_class_numbers_2026-12-01) | Real quadratic fields of extended Richaud–Degert type with class number at most six | 5 |
| [erdos1140_package](RESULTS.md#erdos1140_package) | Erdős problem 1140 under the Riemann hypothesis for real quadratic fields: the integers $`n`$ with $`n-ax^2`$ always prime, for every $`a\le100`$ | 4 |
| [erdos1141_package](RESULTS.md#erdos1141_package) | Erdős problem 1141 under the Riemann hypothesis for real quadratic fields: the integers $`n`$ with $`n-k^2`$ always prime | 4 |
| [smooth_forms_class_numbers_2026-12-02](RESULTS.md#smooth_forms_class_numbers_2026-12-02) | Class numbers of imaginary quadratic fields in time $`L(d)^{\sqrt2+o(1)}`$ from one Dirichlet $`L`$\-function: — counting smooth reduced forms | 4 |
| [stark-cm-class-numbers](RESULTS.md#stark-cm-class-numbers) | Stark's class number conjecture for CM fields from a zero-free half-plane, with explicit bounds | 11 |
| [subexp_class_numbers_2026-12-02](RESULTS.md#subexp_class_numbers_2026-12-02) | Class numbers of imaginary quadratic fields in subexponential time from one Dirichlet $`L`$\-function: — the relation method without a generating set | 2 |
| [three_distinct_squares_package](RESULTS.md#three_distinct_squares_package) | Sums of three distinct squares: Shallit's conjecture under the generalized Riemann hypothesis | 4 |
| [three_squares_package](RESULTS.md#three_squares_package) | Sums of three positive squares under the Riemann hypothesis for imaginary quadratic fields | 3 |

#### Elliptic-curve ranks

Directory: [`packages/number-theory/elliptic-curve-ranks/`](packages/number-theory/elliptic-curve-ranks/). 12 packages.

| Package | Paper | Results |
| --- | --- | ---: |
| [consequences_package](RESULTS.md#consequences_package) | The congruent number problem after the low-corank Birch–Swinnerton-Dyer theorems / Queneau numbers, perfect shuffles, cyclic numbers and all-one polynomials: four infinitude statements from Artin's conjecture | 9 |
| [multiquadratic_rank_patterns](RESULTS.md#multiquadratic_rank_patterns) | A sharp classification of minimal elliptic-curve rank patterns in real multiquadratic extensions — Boolean cubic rigidity, simultaneous realization, and full BSD in every subfield | 5 |
| [proveit_rank_and_enclosure_2026-12-01](RESULTS.md#proveit_rank_and_enclosure_2026-12-01) | Exact rank spectra and growth slopes in real multiquadratic extensions — Sparse total ranks, five subfield ranks, and a dyadic local test / The sharp regularity threshold for Hilbert–Schmidt ellipsoid enclosure — A weighted Dini criterion, its exact logarithmic boundary, and flat counterexamples in every critical even dimension | 16 |
| [proveit_research_extensions_2026-12-01](RESULTS.md#proveit_research_extensions_2026-12-01) | Cubic elliptic-rank fluctuations and Brownian field flags — Exact cubic marginal laws, equal parity moments, and an invariance principle under growing Boolean perturbations / Joint density energies under a shared random environment — Exact moment domains, Pareto products, and arithmetic collisions | 16 |
| [rank_flag_census](RESULTS.md#rank_flag_census) | An exact rank census of multiquadratic fields and their twists — All intermediate degrees, rank-constrained flags, and fixed-parameter counting of marked quadratic restrictions | 2 |
| [rank_fluctuations_2026-12-01](RESULTS.md#rank_fluctuations_2026-12-01) | Rank fluctuations invisible to every moment — An exact census of ranks over intermediate fields, two different arithmetic limit laws, and rigidity for a fixed curve | 14 |
| [rank_spectra_and_operator_bounds_2026-12-01](RESULTS.md#rank_spectra_and_operator_bounds_2026-12-01) | A single numerical-range constant for operator divided differences / Exact rank spectra and optimal rank-query reconstruction — Elliptic curves over real multiquadratic fields, decomposable cubic patterns, and all intermediate fields | 14 |
| [simultaneous_multiquadratic_ranks](RESULTS.md#simultaneous_multiquadratic_ranks) | Simultaneous Minimal-Rank Geometry, Sharp $`2`$\-Adic Divisibility, and Quantized Flag Correlations for Elliptic Curves over Real Multiquadratic Fields | 6 |
| [simultaneous_rank_universality_2026-12-02](RESULTS.md#simultaneous_rank_universality_2026-12-02) | Simultaneous rank universality in multiquadratic fields — A shared cubic obstruction, independent-set lattices, and arithmetic complexity | 7 |
| [twist-ranks-and-split-forests](RESULTS.md#twist-ranks-and-split-forests) | The forest below a growing split level — A sharp threshold and a joint size and height law for quadratic preimages at primes / Perfect matchings as densities of Mordell–Weil ranks — An inverse theorem for simultaneous quadratic twists | 9 |
| [universal_arithmetic_tower](RESULTS.md#universal_arithmetic_tower) | A universal multiquadratic tower with exact rank growth and persistent BSD defects — Simultaneous low-rank character components, effective Northcott bounds, and real/CM subfields | 3 |
| [universal_multiquadratic_tower](RESULTS.md#universal_multiquadratic_tower) | A universal multiquadratic tower with exact half-degree elliptic rank growth, Northcott property, and eventual BSD control | 1 |

#### Prime splitting and number fields

Directory: [`packages/number-theory/prime-splitting-and-number-fields/`](packages/number-theory/prime-splitting-and-number-fields/). 16 packages.

| Package | Paper | Results |
| --- | --- | ---: |
| [arithmetic_equivalence](RESULTS.md#arithmetic_equivalence) | Arithmetic equivalence from small primes — A Galois-closure-free effective second-moment theorem | 5 |
| [distinguishing_primes_and_binary_automata](RESULTS.md#distinguishing_primes_and_binary_automata) | When two number fields disagree at the fewest primes / Exponential two-way state complexity on a binary cycle with one branching transition | 4 |
| [extremal_prime_families](RESULTS.md#extremal_prime_families) | Simultaneous extremal prime splitting — Partial spreads, central extensions, and sharp family capacities | 4 |
| [frobenius_prime_certificates](RESULTS.md#frobenius_prime_certificates) | Polynomial-scale prime certificates for Frobenius identities — Exact conditional moments, arithmetic equivalence, and Galois-group tests after the totally real/CM extended Riemann hypothesis | 7 |
| [partial_prime_splitting_research](RESULTS.md#partial_prime_splitting_research) | A common-shock phase transition for arithmetic covering arrays — Partial prime-splitting patterns in growing families of totally real quartic fields | 4 |
| [prime_covering_transition](RESULTS.md#prime_covering_transition) | A Poisson–Gumbel–Gaussian transition in repeated arithmetic covering arrays — Growing multiplicity, common shocks, and an exact fluctuation law | 3 |
| [prime_fingerprints](RESULTS.md#prime_fingerprints) | Small primes distinguish number fields in prescribed progressions — A normal-closure-free quantitative theorem from totally real ERH | 4 |
| [prime_splitting_gumbel_research](RESULTS.md#prime_splitting_gumbel_research) | A Gumbel law for collecting all simultaneous prime-splitting patterns — An explicit squarefree-discriminant family of totally real quartic fields | 3 |
| [prime_splitting_transition](RESULTS.md#prime_splitting_transition) | A Gaussian–Gumbel phase transition in repeated prime-splitting patterns — A two-scale extremal law for totally real quartic fields | 5 |
| [proveit_extensions_2026-12-01](RESULTS.md#proveit_extensions_2026-12-01) | Three extensions of the ProveIt theorem collection — Critical collision laws, elliptic rank fluctuations, and trace formulas without a parity restriction / The critical collision law for random arithmetic measures — Brownian maxima, a full critical window, and an essential singularity of density energy / Removing the parity restriction in numerical-range trace formulas — A single boundary representation gives an order-independent constant / Elliptic rank fluctuations with two limiting laws and one moment sequence — A universal Markov law along random multiquadratic subfield flags | 23 |
| [proveit_fluctuation_theorems_2026-12-01](RESULTS.md#proveit_fluctuation_theorems_2026-12-01) | Two fluctuation theorems from the ProveIt collection — Critical collision records and ranks along entire field flags / Universal rank fluctuations along multiquadratic field flags — A signed restriction process and a central limit theorem for an entire tower / A Brownian record law at the collision threshold — Exact-scale renewal envelopes and an exponential law for exploding density energy | 16 |
| [quadratic_preimage_trees](RESULTS.md#quadratic_preimage_trees) | How often does a prime see a prescribed quadratic preimage tree? | 6 |
| [repeated_prime_splitting](RESULTS.md#repeated_prime_splitting) | A Gaussian–Gumbel transition in repeated prime splitting — Two-scale arithmetic extreme values and a strong rare-pattern reduction | 4 |
| [robust_prime_fingerprints](RESULTS.md#robust_prime_fingerprints) | Two sharp identification thresholds for prime-splitting fingerprints — Poisson collisions, Gaussian ambiguity, and robust arithmetic identification | 6 |
| [sextic-prime-densities](RESULTS.md#sextic-prime-densities) | How often can two sextic fields look alike? — Sharp prime-density thresholds for fixed points and splitting types | 3 |
| [simultaneous_primitive_rotations](RESULTS.md#simultaneous_primitive_rotations) | Simultaneous primitive roots on compact rational tori — Exact densities from the extended Riemann hypothesis for totally real and CM fields | 3 |

#### Primes, divisors and additive problems

Directory: [`packages/number-theory/primes-divisors-and-additive-problems/`](packages/number-theory/primes-divisors-and-additive-problems/). 15 packages.

| Package | Paper | Results |
| --- | --- | ---: |
| [common_divisor_exponents](RESULTS.md#common_divisor_exponents) | The three-to-four transition for common divisor exponents — Exact dimensions of intersections of Poisson–Dirichlet subsum sets, and arithmetic limit theorems | 4 |
| [divisor_phase_transition](RESULTS.md#divisor_phase_transition) | A singular-to-absolutely-continuous transition for logarithmic divisors of consecutive integers | 4 |
| [divisor_ratio_phase_transition](RESULTS.md#divisor_ratio_phase_transition) | A sharp density-integrability transition for divisor ratios of prime predecessors | 4 |
| [divisor_relation_laws](RESULTS.md#divisor_relation_laws) | A relation spectrum and a random fractal limit for divisors of prime predecessors — Consequences of the Poisson–Dirichlet law for $`p-1`$ | 8 |
| [generic_information_law](RESULTS.md#generic_information_law) | Optimal Generic Information from Discrete Logarithms — A Poisson–Dirichlet law at random primes | 11 |
| [marked_joint_pd_proof](RESULTS.md#marked_joint_pd_proof) | A marked joint Poisson–Dirichlet law for consecutive integers | 5 |
| [power_frequency_gaps_2026-12-02](RESULTS.md#power_frequency_gaps_2026-12-02) | Zero-free intervals for power frequencies — An upper bound within a few per cent of the lower bound, for a question of Kozma and Oravecz left open in the ProveIt article on Dirichlet GRH | 2 |
| [power_gap_extension](RESULTS.md#power_gap_extension) | A certified improvement for zero-free intervals of square frequencies — A continuous covering principle and rational Fourier-block certificates | 3 |
| [prime_constellation_packing](RESULTS.md#prime_constellation_packing) | Almost-complete packings by growing polynomial-difference grids | 7 |
| [prime_polynomial_cubes](RESULTS.md#prime_polynomial_cubes) | Growing-dimensional polynomial Hilbert cubes of completely split primes in short intervals — A power-saving recurrence transfer from pairs to proper cubes | 5 |
| [prime_power_cutoffs](RESULTS.md#prime_power_cutoffs) | A prime plus a multiple of a prime $`k`$\-th power: the fifth-power census and the growth of the largest exception | 6 |
| [prime_progressions_research](RESULTS.md#prime_progressions_research) | Prime progressions whose common difference generates every residue group — Uniform multiplicative orders for growing families of rational numbers | 5 |
| [prime_progressions_short_intervals](RESULTS.md#prime_progressions_short_intervals) | Prime Arithmetic Progressions in Short Intervals, Linnik-Scale Residue Classes, and Sub-Logarithmic Sparse Sequences | 7 |
| [simultaneous_geometric_holes](RESULTS.md#simultaneous_geometric_holes) | Simultaneous holes in geometric progressions | 4 |
| [split_prime_cubes](RESULTS.md#split_prime_cubes) | Prime-polynomial Hilbert cubes of completely split primes at quadratic logarithmic discriminant height | 5 |

### Algebraic and complex geometry

Directory: [`packages/algebraic-and-complex-geometry/`](packages/algebraic-and-complex-geometry/). 3 packages.

| Package | Paper | Results |
| --- | --- | ---: |
| [abelian_type_chow_finite_fields](RESULTS.md#abelian_type_chow_finite_fields) | Chow groups of varieties of abelian type over finite fields: the conjectures of Beilinson and Parshin, semisimple Chow motives, and a Kähler package | 12 |
| [hurwitz_dessin_undecidability](RESULTS.md#hurwitz_dessin_undecidability) | Undecidable Factorization Lattices of Uniform Hurwitz Dessins — A fixed genus-fourteen base, an exact monodromy lift, and halting-complete degree and genus bounds | 6 |
| [proveit_research_2026-12-01](RESULTS.md#proveit_research_2026-12-01) | How many factors generate every algebraic cycle? — Determinant bounds, exact descent, and sharp cyclotomic laws for Chow rings of all powers of abelian varieties over finite fields / Uniform continuum comparison for matrix currents and a fractional-power Fermi-sea transition / Three mathematical extensions of ProveIt — Sharp cycle-generation laws, critical tensor faces, and uniform matrix-current energetics / Critical faces and finite-copy tensor extraction — A general half-integer loss law, periodic constants, and a weighted-path phase diagram | 22 |

### Real and complex analysis

Directory: [`packages/real-and-complex-analysis/`](packages/real-and-complex-analysis/). 2 packages.

| Package | Paper | Results |
| --- | --- | ---: |
| [fabius-derivatives](RESULTS.md#fabius-derivatives) | Three universal derivatives and an obstruction at the fourth | 6 |
| [projection_dimension_research](RESULTS.md#projection_dimension_research) | Countable projection-dimension spectra and arithmetic singularity of Cantor convolutions | 8 |

### Convex and metric geometry

Directory: [`packages/convex-and-metric-geometry/`](packages/convex-and-metric-geometry/). 5 packages.

| Package | Paper | Results |
| --- | --- | ---: |
| [mahler_entropy_duality](RESULTS.md#mahler_entropy_duality) | Sharp Functional Mahler Inequalities, Log-Concave Entropy–Covariance Duality, Lattice Transference, and Tube-Domain Bergman Kernels | 7 |
| [near_ball_sdp](RESULTS.md#near_ball_sdp) | Smooth Near-Euclidean Bodies with Robust Exponential Semidefinite Complexity — Algebraic smoothing, sharp lift exponents, and efficient randomized membership | 2 |
| [nearly_euclidean_hyperbolicity](RESULTS.md#nearly_euclidean_hyperbolicity) | Nearly Euclidean hyperbolicity cones without semidefinite lifts — A fixed-degree, centrally symmetric, uniformly convex strengthening of the claimed counterexample to the Projected Lax Conjecture | 7 |
| [proveit_flat_square_and_companion_theorems](RESULTS.md#proveit_flat_square_and_companion_theorems) | Convex geometry / A flat square that escapes every Hilbert–Schmidt ellipsoid / One list of rational squares with every infinite compact zero-dimensional accumulation space | 11 |
| [renewal_and_convexity_2026-12-01](RESULTS.md#renewal_and_convexity_2026-12-01) | Sharp information stability for the even $`L_p`$ Minkowski problem — Exact nonlinear moduli, entropy contraction, and near-disk extremizers / A Common Renewal Clock for Overlapping Random Series — Logarithmic errors, Gaussian fluctuations, and exact moment exponents with applications to divisors of prime predecessors | 11 |

### Theoretical computer science

Directory: [`packages/theoretical-computer-science/`](packages/theoretical-computer-science/). 204 packages in 9 subcategories.

#### Tensor rank and tensor conversion

Directory: [`packages/theoretical-computer-science/tensor-rank-and-tensor-conversion/`](packages/theoretical-computer-science/tensor-rank-and-tensor-conversion/). 29 packages.

| Package | Paper | Results |
| --- | --- | ---: |
| [asymptotic_complexity_research_2026-12-02_3](RESULTS.md#asymptotic_complexity_research_2026-12-02_3) | Asymptotic Complexity Beyond the Catalog — Tensor conversion with identical bipartition ranks, and exact computation in finite-memory dynamics / Exact Computation After Finite Memory Loss — Sharp eventual-rank laws, a classification of rational matrix functions, and a two-step/three-step threshold for Markov response / Hard asymptotic tensor conversion — An exact cube formula, sparse coNP-hardness, and identical data across every bipartition | 14 |
| [asymptotic_sum_formula](RESULTS.md#asymptotic_sum_formula) | The exact asymptotic sum formula for matrix multiplication — A curved-simplex duality for rectangular exponents, with applications to semisimple algebras, group-theoretic constructions and uniquely solvable puzzles | 18 |
| [binary_kernel_complexity](RESULTS.md#binary_kernel_complexity) | The Logarithmic Exponent of Binary Tensor-Product Transforms — Characteristic-two degenerations, robust direct sums, and Boolean-lattice convolutions | 5 |
| [circumradius_law_2026-12-02](RESULTS.md#circumradius_law_2026-12-02) | The circumradius law — Universal lower bounds for the asymptotic rank of tensors in every rectangular format and every odd order | 8 |
| [coarsening_barrier](RESULTS.md#coarsening_barrier) | A sharp coarsening barrier in the asymptotic spectrum of tensors — Discrete transport, a lattice–continuum phase transition, and growing-order blindness of exact local restrictions | 6 |
| [coarsening_spectrum_research](RESULTS.md#coarsening_spectrum_research) | Coarsening-invisible obstructions to asymptotic tensor conversion — A determinantal construction, a nonpolyhedral order cone, and finite-test impossibility over every field | 5 |
| [cubical_tensor_conversion](RESULTS.md#cubical_tensor_conversion) | The square-root law for switched tensor networks — Exact leading conversion rates, entropic corrections, and cubical rigidity over every field | 3 |
| [gorenstein_tensor_complexity_2026-12-02](RESULTS.md#gorenstein_tensor_complexity_2026-12-02) | Universal asymptotic tensor complexity in short local Gorenstein algebras | 11 |
| [graph_tensor_amortization_research](RESULTS.md#graph_tensor_amortization_research) | The exponential amortization law for graph tensor libraries — A sharp library-size transition, uniform over fields, and constant-factor rank bounds for forest ensembles | 6 |
| [graph_tensor_rigidity](RESULTS.md#graph_tensor_rigidity) | Rigidity and vanishing-gap hardness for asymptotic graph tensor rank — Fractional odd-cycle packings, exact planar-derived families, and the geometry of near-saturation | 7 |
| [heterogeneous_matrix_batches](RESULTS.md#heterogeneous_matrix_batches) | Sharp logarithmic amortization for heterogeneous matrix multiplication batches — Optimal spectral discretization and a fully polynomial approximation scheme | 4 |
| [matrix_multiplication_obstructions](RESULTS.md#matrix_multiplication_obstructions) | Sharp Group-Theoretic, Combinatorial, and Algorithmic Obstructions from the Exact Rectangular Matrix Multiplication Exponent | 7 |
| [multipartite_tensor_rank_research](RESULTS.md#multipartite_tensor_rank_research) | An exact mass law for multipartite graph tensors — Three-block certificates, the partition barrier, and linear rank amortization | 5 |
| [permuted_tensor_rank_research_2026-12-03](RESULTS.md#permuted_tensor_rank_research_2026-12-03) | Permutation-induced nonmultiplicativity of asymptotic tensor rank — NP-completeness for a fixed family of binary graph tensors | 4 |
| [proveit_boundary_and_capacity_2026-12-01](RESULTS.md#proveit_boundary_and_capacity_2026-12-01) | The minimum spectral prices of hypergraph shares — Exact asymptotic extraction from tagged networks, a cut-oracle algorithm, and strict catalytic thresholds / Logarithmic displacement of a spectral quantile transition — Sharp conditional laws, an exact critical window, and two spectra with different boundary limits | 17 |
| [proveit_graph_tensor_rank_hardness](RESULTS.md#proveit_graph_tensor_rank_hardness) | Hardness of approximating an asymptotic tensor rank exponent — Quantitative triangle rigidity and a binary, bounded-degree reduction | 6 |
| [sharp_kronecker_rank_law](RESULTS.md#sharp_kronecker_rank_law) | Sharp heterogeneous Kronecker rank savings — An exact three-regime law for matrix multiplication tensor batches | 6 |
| [sharp_tensor_simulation_research](RESULTS.md#sharp_tensor_simulation_research) | A sharp $`\sqrt{2}`$ law for tensor simulation — Optimal shared-label overhead, circuit comparison, and uniform binary witnesses | 7 |
| [switched_wire_hierarchy](RESULTS.md#switched_wire_hierarchy) | A sharp hierarchy of multipartite tensor conversion tests — Extremal coarsenings, linear separations, and an exact entropy crossover for switched wires | 4 |
| [tensor_coarsening_hierarchy_2026-12-01](RESULTS.md#tensor_coarsening_hierarchy_2026-12-01) | A quantitative hierarchy for multipartite tensor conversion — Exact conversions after every grouping into a prescribed number of parties, with growing global cost and a sharp geometric obstruction | 10 |
| [tensor_dimension_hierarchies](RESULTS.md#tensor_dimension_hierarchies) | Dimension hierarchies for tensor conversion — Arbitrarily strong obstructions invisible to bounded coalitions and Euclidean tests, and exact wire-conversion rates | 6 |
| [tensor_geometry_results_2026-12-01](RESULTS.md#tensor_geometry_results_2026-12-01) | An obstruction invisible to every growing-party coarsening — A sharp quantitative hierarchy for exact tensor conversion / Cyclic tensor conversion: planar optimization and sharp leading rates | 11 |
| [tensor_order_universality](RESULTS.md#tensor_order_universality) | Universal asymptotic tensor orders invisible under every proper grouping — An application of Euclidean spectral prices | 4 |
| [tensor_real_algebraic_completeness_2026-12-03](RESULTS.md#tensor_real_algebraic_completeness_2026-12-03) | Real-algebraic completeness of asymptotic tensor conversion — Sparse binary tensors indistinguishable by grouped basis permutations | 4 |
| [tensor_spectrum_conversion_gap](RESULTS.md#tensor_spectrum_conversion_gap) | An unbounded gap beyond non-crossing tensor spectra — Sharp-order multipartite conversion costs invisible to every tripartite coarsening | 5 |
| [tensor_three_cluster_research](RESULTS.md#tensor_three_cluster_research) | The three-cluster principle for planar tensor spectra — Exact weighted exponents, the odd-order circumradius question, and higher-dimensional decomposable hulls | 10 |
| [tree_tensor_activation](RESULTS.md#tree_tensor_activation) | Exact tensor extraction on trees | 9 |
| [tripartite_conversion](RESULTS.md#tripartite_conversion) | Exact conversion laws for tripartite shared-label tensors — Sharp cut gaps, heterogeneous direct sums, and quartic rates | 6 |
| [universal_tensor_sources](RESULTS.md#universal_tensor_sources) | Universal under Every Coarse View — Quantitative obstructions to tensor conversion, an exact spectral optimum, and the size of universal matching libraries | 9 |

#### Fast matrix algorithms

Directory: [`packages/theoretical-computer-science/fast-matrix-algorithms/`](packages/theoretical-computer-science/fast-matrix-algorithms/). 25 packages.

| Package | Paper | Results |
| --- | --- | ---: |
| [cauchy_displacement_research_2026-12-02](RESULTS.md#cauchy_displacement_research_2026-12-02) | Scalar hardness at low displacement rank | 2 |
| [cauchy_pseudoinverse_research_2026-12-03](RESULTS.md#cauchy_pseudoinverse_research_2026-12-03) | The exact cost of structured Moore–Penrose inversion | 4 |
| [clique_extension_research](RESULTS.md#clique_extension_research) | A sharp power law for clique extension — Exact rectangular multiplication, a nonlinear simplex inequality, and optimal recursive exponents | 3 |
| [cycle_rank_path_statistics](RESULTS.md#cycle_rank_path_statistics) | The Cycle-Rank Law for Batched Path Matrix Statistics — Fractional matroid density, sharp tensor-rank loss, and a planar obstruction | 8 |
| [displacement_rank_law](RESULTS.md#displacement_rank_law) | The Sharp Displacement-Rank Law for Implicit Matrix Products — Full-rank correction, determinant and inverse complexity, and heterogeneous chains | 3 |
| [exact_rectangular_matrix_exponents](RESULTS.md#exact_rectangular_matrix_exponents) | Exact Closed-Form Exponents for Dynamic Matrix Inversion, Sparse and Dominance Products, and Shortest Paths under $`\omega = 9/4`$ | 7 |
| [folded_rank_correction](RESULTS.md#folded_rank_correction) | From low-rank matrix-product verification to exact error correction — Online convolution decoding of optimal folded syndromes | 3 |
| [four_cycle_research](RESULTS.md#four_cycle_research) | Sparse Four-Cycle Counting and All-Edge Sensitivity — A deterministic exponent of $`(13-\sqrt{19})/6`$ | 3 |
| [gaussian_convolution_latency](RESULTS.md#gaussian_convolution_latency) | The latency exponent of exact convolution — A fixed Gaussian kernel, causal inversion, and arbitrary batching | 3 |
| [low_rank_product_research](RESULTS.md#low_rank_product_research) | The Exact Complexity of Low-Rank Matrix Products — Deterministic rank-adaptive recovery, a heterogeneous chain law, and matching arithmetic lower bounds | 2 |
| [matrix_sketch_rank_2026-12-03](RESULTS.md#matrix_sketch_rank_2026-12-03) | Sharp complexity of linear sketches of matrix products — A shape-sensitive compression theorem and rigidity of optimal measurement spaces | 5 |
| [matrix_speedups_extended](RESULTS.md#matrix_speedups_extended) | Further Exact Matrix-Algorithm Speed-Ups from Rectangular Matrix Multiplication | 5 |
| [model_checking_tropical_shapley_apsp_2026-12-01](RESULTS.md#model_checking_tropical_shapley_apsp_2026-12-01) | Model checking, max-plus systems, Shapley games and shortest paths below $`n^{5/2}`$ — Consequences of catalogued algorithmic theorems from three sources | 13 |
| [online_matrix_latency_complexity](RESULTS.md#online_matrix_latency_complexity) | Preprocessing Cannot Defeat the Latency Cost of Exact Matrix Queries — Sharp streaming exponents, scalar readouts, and a rectangular latency transition | 4 |
| [optimal_matrix_powering](RESULTS.md#optimal_matrix_powering) | The optimal joint arithmetic exponent for raising a square matrix to an integer power | 6 |
| [persistent_triangle_research](RESULTS.md#persistent_triangle_research) | The static complexity of fully persistent sparse products — Cross-version dot products, dynamic triangle traces, and an exponent of $`18/13`$ | 7 |
| [random_access_space_2026-12-02](RESULTS.md#random_access_space_2026-12-02) | Random-access time in two-thirds-power space — A paging theorem for weighted-path evaluation, a dimension-free bound for multidimensional machines, and $`n^{3/2}`$ time lower bounds for linear space | 11 |
| [rank_error_verification](RESULTS.md#rank_error_verification) | Deterministic matrix-product verification with low-rank errors — A quadratic rank-exponent law and an optimal arithmetic exponent for folded syndromes | 4 |
| [rank_residual_research](RESULTS.md#rank_residual_research) | Sharp Rank-Sensitive Matrix Residual Correction — Optimal deterministic arithmetic exponents, compressed versus dense output, and arbitrary cancellation in sums of matrix chains | 5 |
| [rectangular_mm_speedups](RESULTS.md#rectangular_mm_speedups) | Exact Closed-Form Asymptotic Speed-Ups for Graph and Matrix Algorithms via Rectangular Matrix Multiplication | 6 |
| [sharp_matrix_powering_laws](RESULTS.md#sharp_matrix_powering_laws) | Sharp Rank–Exponent Tradeoffs for Matrix Powering — Dense and canonical factored outputs, even for positive-definite matrices | 2 |
| [sparse_chain_complexity](RESULTS.md#sparse_chain_complexity) | The Exact Complexity of Output-Sparse Matrix Chains — A sharp two-factor/three-factor transition and a five-profile law for heterogeneous dimensions | 5 |
| [sparse_dominance_lca_exponents_2026-12-02](RESULTS.md#sparse_dominance_lca_exponents_2026-12-02) | Closed-form exponents for sparse matrix multiplication, dominance products and lowest common ancestors — Consequences of the catalogued exact rectangular exponents | 4 |
| [tree_path_complexity](RESULTS.md#tree_path_complexity) | Exact Complexity of Batched Tree-Path Matrix Statistics — A sharp incidence-matroid bound, an instance-sensitive tensor law, and one-scalar hardness | 7 |
| [weighted_threshold_research](RESULTS.md#weighted_threshold_research) | Deterministic weighted threshold products below cubic time — Exact quantiles, reusable witness certificates, and derivatives of shortest-path partition functions | 4 |

#### Multiplication in algebras and convolution

Directory: [`packages/theoretical-computer-science/multiplication-in-algebras-and-convolution/`](packages/theoretical-computer-science/multiplication-in-algebras-and-convolution/). 14 packages.

| Package | Paper | Results |
| --- | --- | ---: |
| [asymptotic_complexity_research_2026-12-02](RESULTS.md#asymptotic_complexity_research_2026-12-02) | Hard Multiplication Invisible to One-Element Calculations — Exact complexity in commutative local algebras and polynomial coordinates on additive groups / Removing the degree restriction from subexponential quantum energy approximation / Three conditional advances in asymptotic complexity — Research derived from the ProveIt theorem collection / One coefficient at the Fourier complexity scale — A characteristic trichotomy, a quadratic threshold, and regular implicit computation | 14 |
| [boolean_incidence_improvement](RESULTS.md#boolean_incidence_improvement) | Incidence-algebra multiplication below $`3.5^n`$ — Adaptive endpoint partitions of Boolean-lattice tensor powers | 4 |
| [budgeted_tensor_sum_quiver_complexity_2026-12-03](RESULTS.md#budgeted_tensor_sum_quiver_complexity_2026-12-03) | A budgeted asymptotic sum theorem for matrix multiplication — Sharp output-sensitive complexity of radical products and truncated quiver algebras | 8 |
| [characteristic_convolution](RESULTS.md#characteristic_convolution) | A characteristic-dependent complexity law for nonabelian convolution — Modular near-linearity, exact spectral exponents, and a polynomial-center separation | 4 |
| [hidden_complexity_2026-12-02](RESULTS.md#hidden_complexity_2026-12-02) | Hidden complexity and a sharp convolution transition — Three asymptotic-complexity consequences of the ProveIt theorem collection | 8 |
| [incidence_complexity](RESULTS.md#incidence_complexity) | Faster multiplication in incidence algebras of product posets — Two spectral decompositions, a certified Boolean-lattice exponent, and near-linear high-degree families | 4 |
| [nonabelian_convolution_complexity](RESULTS.md#nonabelian_convolution_complexity) | The Exact Complexity of Nonabelian Convolution — An entropy–rectangular-exponent law and a rare-representation phase transition | 5 |
| [path_algebra_complexity_2026-12-02](RESULTS.md#path_algebra_complexity_2026-12-02) | Sharp complexity of acyclic path algebras — A longest-path law, two-sided heavy chains, and optimal inversion | 5 |
| [path_algebra_instance_law](RESULTS.md#path_algebra_instance_law) | Instance-optimal exponents for acyclic path algebras — A reversible rectangular compiler and a sharp branching transition | 4 |
| [path_algebra_instance_law_2](RESULTS.md#path_algebra_instance_law_2) | Instance-optimal multiplication in acyclic path algebras — Independent rectangular products from a monotone logarithmic potential | 3 |
| [perfect_centerless_complexity_2026-12-02](RESULTS.md#perfect_centerless_complexity_2026-12-02) | Perfect centerless groups with programmable characteristic complexity gaps — Sharp exponents for convolution, powering, and generic inversion | 1 |
| [proveit_complexity_results_2026-12-02](RESULTS.md#proveit_complexity_results_2026-12-02) | Multiplication and inversion beyond the semisimple quotient — A sharp $`49/45`$ law for square-zero radicals, complete complexity profiles, and optimal one-dimensional batching / Degree-constrained spanning forests below the exponential scale — A joint rank and feedback-edge algorithm for dense weighted graphs | 14 |
| [subset_transform_complexity_2026-12-01](RESULTS.md#subset_transform_complexity_2026-12-01) | Faster Subset Convolution and Component Polynomials — Sharp Boolean-lattice transform complexity and a square-root saving in partition calculus, conditional on the catalogued Fourier bounds | 12 |
| [symmetric_operator_complexity_2026-12-03](RESULTS.md#symmetric_operator_complexity_2026-12-03) | The sharp exponent of permutation-invariant matrix multiplication — A fast Schur-coordinate transform, an exact tensor-rank law, and a scalar trace lower bound | 5 |

#### Arithmetic complexity of matrix functions

Directory: [`packages/theoretical-computer-science/arithmetic-complexity-of-matrix-functions/`](packages/theoretical-computer-science/arithmetic-complexity-of-matrix-functions/). 25 packages.

| Package | Paper | Results |
| --- | --- | ---: |
| [affine_defect_arbitrary_spectra](RESULTS.md#affine_defect_arbitrary_spectra) | The affine-defect law for arbitrary spectra — Universal mixed-jet lower bounds and optimal rational matrix calculus | 4 |
| [affine_defect_matrix_functions](RESULTS.md#affine_defect_matrix_functions) | The Affine-Defect Law for Matrix Functions on Fixed Spectral Orbits — Sharp arithmetic exponents, a two-branch cancellation gadget, and a square-root threshold | 5 |
| [asymptotic_complexity_2026-12-02](RESULTS.md#asymptotic_complexity_2026-12-02) | One scalar attention loss retains the full rectangular matrix multiplication exponent / Every Expander Is Hard for Exact Gaussian Normalization Graph minors, smooth computation, and a universal $`N^{9/8}`$ lower bound | 12 |
| [barrier_curvature_research](RESULTS.md#barrier_curvature_research) | Sharp arithmetic complexity of log-determinant curvature — Exact Hessians, spectral moments, and matrix-free queries | 4 |
| [cyclic_spectral_complexity_2026-12-03](RESULTS.md#cyclic_spectral_complexity_2026-12-03) | Global spectral hardness invisible to every proper block spectrum — An exact girth threshold for individual characteristic coefficients and power traces | 7 |
| [determinant_coefficient_complexity](RESULTS.md#determinant_coefficient_complexity) | One coefficient is as hard as the entire determinant series — A sharp arithmetic complexity law, a quadratic–cubic transition, and rectangular extensions | 6 |
| [determinant_complexity_2026-12-02](RESULTS.md#determinant_complexity_2026-12-02) | One determinant coefficient retains two complexity scales — Sharp arithmetic bounds for well-conditioned polynomial matrices and heterogeneous batches | 3 |
| [many_particle_complexity](RESULTS.md#many_particle_complexity) | One Many-Particle Overlap Retains Rectangular Matrix Multiplication Complexity — Sharp exponents on all fixed permutation-symmetry sectors, even on isospectral and orthogonal promises | 3 |
| [pauli_observable_complexity](RESULTS.md#pauli_observable_complexity) | The Exact Cost of Pauli Observables — A symplectic classification, a sharp $`9/8`$ law, and typical hardness for dense amplitude data | 7 |
| [planar_laplacian_complexity_2026-12-02](RESULTS.md#planar_laplacian_complexity_2026-12-02) | A sharp $`9/8`$ exponent for planar shifted Laplacians — Exact determinants, local Gaussian covariance, and rooted-forest statistics with positive bounded weights | 4 |
| [planar_spanning_tree_complexity](RESULTS.md#planar_spanning_tree_complexity) | Graph-minor barriers for exact weighted spanning trees — The sharp $`9/8`$ grid exponent, local marginals, and a treewidth law | 4 |
| [principal_angle_complexity](RESULTS.md#principal_angle_complexity) | The Exact Complexity of Principal-Angle Invariants — A representation-dependent exponent, a complete spectral dichotomy, and lower bounds on every open subset of a Grassmannian | 3 |
| [principal_angle_complexity_2026-12-03](RESULTS.md#principal_angle_complexity_2026-12-03) | One Principal-Angle Statistic Retains Matrix Multiplication Complexity — A sharp rectangular law on products of Stiefel manifolds | 4 |
| [proveit_asymptotic_complexity_2026-12-01_2](RESULTS.md#proveit_asymptotic_complexity_2026-12-01_2) | Exact arithmetic complexity of low-rank Gaussian normalization — A curved rank law, a square-root threshold for full inversion, and lower bounds arbitrarily close to the identity / Complete witnesses below quadratic preprocessing — Deterministic thin-product reporting, output-sensitive queries, and dynamic weights on a fixed support envelope | 23 |
| [proveit_complexity_2026-12-02](RESULTS.md#proveit_complexity_2026-12-02) | Exact quadratic regularization paths with strongly polynomial delay / One return probability retains matrix-multiplication cost — A sharp $`9/8`$ exponent for almost uniform reversible walks with the first two return probabilities fixed | 6 |
| [remote_logdet_research](RESULTS.md#remote_logdet_research) | One Remote Coefficient Retains the Full Matrix Complexity — A sharp two-parameter law for formal log-determinants | 6 |
| [scalar_matrix_complexity_2026-12-01](RESULTS.md#scalar_matrix_complexity_2026-12-01) | One scalar retains matrix-multiplication cost — Sharp exact complexity of banded and rectangular Gram statistics arbitrarily close to the identity | 9 |
| [sparse_gaussian_9_8](RESULTS.md#sparse_gaussian_9_8) | The exact $`9/8`$ exponent for sparse Gaussian determinants — A bounded-degree transfer of matrix-multiplication border rank, with matching elimination, covariance, and rooted-forest consequences | 8 |
| [spectral_complexity_2026-12-03](RESULTS.md#spectral_complexity_2026-12-03) | Exact spectral statistics on every bounded-degree expander — Graph-minor contraction of analytic differentials, thermal entropy hardness, and near-linear deterministic approximation | 5 |
| [spectral_moment_hiding_2026-12-03](RESULTS.md#spectral_moment_hiding_2026-12-03) | Spectral-moment hiding: the first unknown moment is as hard as matrix multiplication | 5 |
| [stationary_variance_complexity_2026-12-02](RESULTS.md#stationary_variance_complexity_2026-12-02) | One Stationary Variance Is as Hard as Matrix Multiplication — Rank-one forcing, a fixed observed coordinate, and exact complexity arbitrarily close to a scalar matrix | 2 |
| [sylvester_pole_rank](RESULTS.md#sylvester_pole_rank) | One entry of a rank-one Sylvester solution retains matrix-multiplication complexity — A pole-rank law for local resolvent statistics | 7 |
| [trace_invariant_complexity](RESULTS.md#trace_invariant_complexity) | The Sharp Complexity Classification of Rational Matrix Invariants — Rational trace algebras, mixed jets, and well-conditioned correlation matrices | 4 |
| [treewidth_inverse_research_2026-12-02](RESULTS.md#treewidth_inverse_research_2026-12-02) | The square-root treewidth transition for full Laplacian inversion — Sharp rectangular complexity, all-pairs resistances, and logarithm-free selected inversion | 5 |
| [treewidth_laplacian_research](RESULTS.md#treewidth_laplacian_research) | A sharp treewidth law for exact Laplacian computation — Partition functions, inverse moments and marginal probabilities | 4 |

#### Permanent hardness, expected determinants and exact inference

Directory: [`packages/theoretical-computer-science/permanent-hardness-expected-determinants-and-exact-inference/`](packages/theoretical-computer-science/permanent-hardness-expected-determinants-and-exact-inference/). 35 packages.

| Package | Paper | Results |
| --- | --- | ---: |
| [annealed_determinant_precision_2026-12-02](RESULTS.md#annealed_determinant_precision_2026-12-02) | A precision staircase for weak random determinants — Linear-input-size approximation and an exact fourth-coefficient barrier | 3 |
| [annealed_determinant_spectral_law](RESULTS.md#annealed_determinant_spectral_law) | A Spectral Law for Annealed Determinants — Arbitrary-rank noncommuting updates, a deterministic approximation scheme, and exact hardness even at full rank | 5 |
| [checkerboard-permanent](RESULTS.md#checkerboard-permanent) | The permanent in a single checkerboard color | 3 |
| [complexity_transfers_2026-12-02](RESULTS.md#complexity_transfers_2026-12-02) | Permanent Complexity in Local Inverse Assignment Inference — Quantitative lower bounds for regular smooth computation and maximum-entropy evaluation near uniform marginals / Removing the Exponent Loss in Connected-Subset Counting — Linear-size hashing, parity projections, and almost-uniform generation on dense graphs | 11 |
| [cubic_matching_research](RESULTS.md#cubic_matching_research) | Hard perfect matching on logarithmic-girth cubic graphs — Quadratic-size odd-cut-preserving projections, a sharp SDP relaxation threshold, and fast numerical evaluation | 3 |
| [exact_connectivity_and_hidden_state_reconstruction_2026-12-02](RESULTS.md#exact_connectivity_and_hidden_state_reconstruction_2026-12-02) | Two Complexity Transfers from the ProveIt Catalog — Exact connectivity and identification of hidden finite-state systems / Exact Connectivity Profiles Below the Exponential Barrier — Bounded independence, component-color interpolation, and unique distance certificates / Exact Identification of Hidden Linear Systems over Every Field — Polynomial matrix probes at the optimal finite horizon | 12 |
| [expander_cut_research](RESULTS.md#expander_cut_research) | Formal arithmetic hardness on every expander, despite easy evaluation over many finite fields | 4 |
| [fixed_coupling_determinants_2026-12-02](RESULTS.md#fixed_coupling_determinants_2026-12-02) | Fixed-coupling hardness of expected determinants — A path-substitution identity, near-linear girth, and an exponential precision gap | 5 |
| [gaussian_inference_research](RESULTS.md#gaussian_inference_research) | Exact Inference Is Hard Arbitrarily Close to a Gaussian — A permanent encoding with bounded analytic features and invisible lower moments | 4 |
| [gaussian_orthant_complexity](RESULTS.md#gaussian_orthant_complexity) | One Gaussian Orthant Retains Permanent Complexity — Common-factor separation, near-orthogonal solid angles, and a one-query bit-hardness theorem | 4 |
| [gaussian_random_observations_complexity](RESULTS.md#gaussian_random_observations_complexity) | Exact Gaussian Inference after Random Observations — Superpolynomial smooth complexity on bipartite subcubic graphs, with deterministic relative approximation | 2 |
| [grid_spin_complexity](RESULTS.md#grid_spin_complexity) | Exact inference on an arbitrarily weakly interacting square lattice A fixed-coupling binary-spin projection, a single-site lower bound, and an exact–approximate complexity separation | 8 |
| [homogeneous_parity_research_2026-12-03](RESULTS.md#homogeneous_parity_research_2026-12-03) | Hidden global complexity under exact local independence — Homogeneous symmetric local rules, maximally independent marginals, and one-query permanent recovery | 3 |
| [ising_screened_correlation_research](RESULTS.md#ising_screened_correlation_research) | One exponentially screened Ising correlation retains permanent complexity — Fixed logarithmic-girth cubic graphs, arbitrary weak ferromagnetism, and subpolynomial precision cost | 3 |
| [limited_independence_determinants](RESULTS.md#limited_independence_determinants) | Exact Determinant Expectations under Nearly Maximal Limited Independence — Fixed rank-one updates, sparse parity blocks, and an exact–approximate separation | 4 |
| [local_inference_hardness_2026-11-30](RESULTS.md#local_inference_hardness_2026-11-30) | Exact local inference near the uniform assignment model — A single matching probability remains algebraically hard under symmetry, double stochasticity, and a fixed uniform diagonal | 6 |
| [local_probabilities_and_rational_rank](RESULTS.md#local_probabilities_and_rational_rank) | Local optical probabilities require superpolynomial smooth and algebraic computation / Undecidable Rational Orthogonal Rank with Complete Local Realizability | 11 |
| [logarithmic_girth_hardcore_circuits](RESULTS.md#logarithmic_girth_hardcore_circuits) | Arithmetic hardness with fast numerical evaluation on logarithmic-girth cubic bipartite graphs — A transfer theorem for the multivariate independence polynomial | 3 |
| [markov_parallel_complexity](RESULTS.md#markov_parallel_complexity) | A sharp parallel-complexity barrier for rapidly mixing Markov chains — Superpolynomial formulas, optimal circuit depth, and indistinguishable early returns | 7 |
| [maximal_independence_determinant_2026-12-02](RESULTS.md#maximal_independence_determinant_2026-12-02) | Exact Determinant Hardness at Maximal Incomplete Independence — Parity masking, exponentially invisible correlations, and a representation-sensitive boundary | 6 |
| [near_identity_permanent](RESULTS.md#near_identity_permanent) | Permanent Hardness Arbitrarily Close to the Identity — A precision separation on positive definite, symmetric, constant-diagonal stochastic matrices | 3 |
| [planar_boundary_complexity](RESULTS.md#planar_boundary_complexity) | Hardness at the boundary of planar hard-core models — Superpolynomial border complexity with unit interior activities, polynomial girth, and deterministic approximation | 4 |
| [proveit_three_player_games_and_gaussian_moments_2026-12-01](RESULTS.md#proveit_three_player_games_and_gaussian_moments_2026-12-01) | Gaussian moments with hard normalization — An explicit hierarchy of nearly Gaussian analytic densities, exact moment matching, and a sharp curvature obstruction / The three-player threshold for rational symmetric equilibrium — Cubic arithmetic gates in anonymous common-payoff games | 9 |
| [rank_two_annealed_determinant](RESULTS.md#rank_two_annealed_determinant) | A Rank-Two Complexity Threshold for Expected Determinants — Exact hardness in commuting, arbitrarily weak random positive updates, with a deterministic approximation scheme | 5 |
| [reliability_research](RESULTS.md#reliability_research) | Arithmetic Hardness of Highly Reliable Cubic Networks — Characteristic-free border lower bounds, logarithmic girth, and an exact-counting separation | 3 |
| [robust_border_complexity](RESULTS.md#robust_border_complexity) | Finite-precision arithmetic hardness on small rational test sets — A linear sampling law from border-circuit lower bounds | 3 |
| [row_code_complexity](RESULTS.md#row_code_complexity) | Sharp Exponential Complexity Under Rowwise Compression — Circulant matrices, two-letter balanced words, and finite nilpotent tests | 5 |
| [shared_interaction_hardness](RESULTS.md#shared_interaction_hardness) | One shared stochastic interaction retains superpolynomial arithmetic complexity — A characteristic-free tagging transfer, positive-definite grid models, and a sharp fourth-order approximation law | 6 |
| [spanning_tree_overlap_research_2026-12-03](RESULTS.md#spanning_tree_overlap_research_2026-12-03) | Exact complexity of random spanning-tree overlap — A fixed-fugacity dichotomy, permanent encodings exponentially close to uniformity, and a deterministic approximation scheme | 10 |
| [spectral_permanent_no_exceptions_2026-12-01](RESULTS.md#spectral_permanent_no_exceptions_2026-12-01) | Permanent Hardness at Every Balanced Two-Point Spectrum — An exact rotation identity, local rational reductions, and constant-diagonal orthogonal projections | 10 |
| [spectral_permanent_research](RESULTS.md#spectral_permanent_research) | Permanent Hardness on Fixed Spectral Orbits — A constant-overhead orthogonal filter, local border lower bounds, and almost perfectly conditioned correlation matrices | 3 |
| [spin_hierarchy_research_2026-12-02](RESULTS.md#spin_hierarchy_research_2026-12-02) | One weakly interacting spin model realizes the entire strict Valiant hierarchy — A width-preserving compiler, positive-field lower bounds, and deterministic approximation | 6 |
| [spin_threshold_research](RESULTS.md#spin_threshold_research) | One bit of high-temperature inference is hard — Randomized exact marginal decisions at every vertex, arbitrarily close to independent spins | 5 |
| [stochastic_matching_research](RESULTS.md#stochastic_matching_research) | Exact hardness and high-order rare-event algorithms for stochastic matching — A complexity separation from the ProveIt theorem collection | 8 |
| [stochastic_matching_research_2](RESULTS.md#stochastic_matching_research_2) | Stochastic Matching on Almost-Acyclic Graphs: Exact Complexity versus Local Approximation | 4 |

#### Exact and approximate counting

Directory: [`packages/theoretical-computer-science/exact-and-approximate-counting/`](packages/theoretical-computer-science/exact-and-approximate-counting/). 35 packages.

| Package | Paper | Results |
| --- | --- | ---: |
| [ProveIt_Asymptotic_Complexity_2026-12-01](RESULTS.md#proveit_asymptotic_complexity_2026-12-01) | All-Length Simple Paths and Exact Sampling in Sparse-Plus-Low-Rank Matrices / Universal Square-Root Complexity of Tensor Transforms — Bounded local dimension, robust lower bounds, and a sharp rank-loss phase transition | 13 |
| [adaptive_rank_research](RESULTS.md#adaptive_rank_research) | Adaptive Rank-Sensitive Contraction — Growing alphabets, arbitrary precision in polynomial space, and a barrier for eliminated-site marginals | 4 |
| [anisotropic_theta_complexity](RESULTS.md#anisotropic_theta_complexity) | Exact Contraction Exponents Beyond Constant-Width Theta Networks — A two-hub bottleneck law, greedy scheduling, and a sharp anisotropic transition | 6 |
| [balanced_hamiltonian_permanents](RESULTS.md#balanced_hamiltonian_permanents) | Optimal Linear-Degree Hamiltonian-to-Permanent Ratios, Sharp Diagonal Scaling, and Two-Sided Ewens Laws for Cross-Ratio-Bounded Matrices | 4 |
| [block_holant_research](RESULTS.md#block_holant_research) | Exact Counting Below the Exponential Scale — Arbitrary-degree histogram constraints, rank-one interactions, and the largest cyclic block | 8 |
| [block_local_hamiltonian_2026-12-02](RESULTS.md#block_local_hamiltonian_2026-12-02) | Block-local subexponential Hamiltonian counting — Signed exterior messages for sparse-plus-low-rank matrices | 3 |
| [bounded_arboricity_complexity](RESULTS.md#bounded_arboricity_complexity) | Subexponential vertex deletion to bounded arboricity — Signed orientation counting, disjoint density reduction, and exact few-cycle pseudoforest counts | 3 |
| [connected_counting_research](RESULTS.md#connected_counting_research) | Subexponential Relative Counting of Connected Vertex Sets — Modular cancellation, multiaffine fingerprints, and sparse hash buckets | 6 |
| [connectivity_complexity_breakthrough](RESULTS.md#connectivity_complexity_breakthrough) | Counting with Connectivity Gates at the New #SAT Scale — Linear-variable parity projection, relative counting, and exact signed interpolation | 13 |
| [cycle_profile_research](RESULTS.md#cycle_profile_research) | Exact cycle profiles of dense matrices with sparse block corrections — Cycle-space inclusion–exclusion, rank-transition completion, and subexponential fugacity evaluation | 7 |
| [degree_constrained_forests](RESULTS.md#degree_constrained_forests) | Rank-compressed signed tensor networks for exact degree-constrained forest counting | 6 |
| [dense_counting_interactive_proofs_2026-12-02](RESULTS.md#dense_counting_interactive_proofs_2026-12-02) | Subexponential honest provers for dense model counting — Residual-scope compression, small-prime sum-check, and signed gate compilation | 6 |
| [dense_global_capacity](RESULTS.md#dense_global_capacity) | Dense Global Constraints at the Sparse Capacity-Mass Scale — Exact finite-difference filters, modular characters, and compressed summary trees | 6 |
| [determinant_partition_research](RESULTS.md#determinant_partition_research) | Exact common bases below the exponential scale — A signed tensor compiler for determinant partition functions, regular-matroid intersections, and simultaneous graph forests | 9 |
| [euler_tour_cycle_rank](RESULTS.md#euler_tour_cycle_rank) | Exact Euler-tour counting below the exponential barrier — A parsimonious incidence-tree reduction, independent of maximum degree, with a cycle-rank parameter | 5 |
| [exact_delta_network](RESULTS.md#exact_delta_network) | Exact-budget feasibility in projected linear delta-matroid networks — A uniform deterministic $`2^{N^{o(1)}}`$ algorithm from quantitative permanent hardness | 4 |
| [gibbs_flow_research](RESULTS.md#gibbs_flow_research) | Gibbs partition functions of binary-capacity integer flows — A polynomial-size multiplicity compiler for discrete-convex energies | 5 |
| [hamiltonian_feedback_rank_2026-12-01](RESULTS.md#hamiltonian_feedback_rank_2026-12-01) | Exact Hamiltonian-cycle sums with a low-rank part and few feedback edges — A uniform subexponential bound in the cycle structure of a sparse correction | 7 |
| [interaction_cycle_rank_simulation](RESULTS.md#interaction_cycle_rank_simulation) | Subexponential Exact Quantum Simulation in Interaction Cycle Rank — Arbitrary coefficient precision and polynomial workspace | 5 |
| [mass_budget_counting](RESULTS.md#mass_budget_counting) | Subexponential exact counting in nonnegative integer programming — Incidence-mass compression for arbitrary hypergraphs and sparse transportation systems | 6 |
| [pfaffian_monoid_complexity](RESULTS.md#pfaffian_monoid_complexity) | Exact global constraints in Pfaffian networks — Deterministic subpolynomial-exponent time from catalogued arithmetic lower bounds | 7 |
| [projected_constraint_counting](RESULTS.md#projected_constraint_counting) | Projected Counting at the Subexponential SAT Scale — Prime-power projectors, exact list-permutation constraints, and canonical component roots | 14 |
| [projected_flow_complexity](RESULTS.md#projected_flow_complexity) | Counting Distinct Observations of Optimal Submodular Flows — An exact elimination law, polynomial-time approximate counting, and a three-family hardness boundary | 4 |
| [proveit_complexity_dec02](RESULTS.md#proveit_complexity_dec02) | Exact Exponents for Block Tensor Networks — and an improved deterministic fine-grained algorithmic bound | 10 |
| [quadratic_sparsification_research](RESULTS.md#quadratic_sparsification_research) | Deterministic subexponential approximation and certified energy histograms for dense quadratic Boolean systems | 7 |
| [quantum_energy_density_2026-12-01](RESULTS.md#quantum_energy_density_2026-12-01) | Subexponential approximation of quantum energy density from exact counting — Arbitrary bounded-degree interactions, vanishing density error, and explicit positive tensor states | 4 |
| [quota_factor_research](RESULTS.md#quota_factor_research) | Approximate Counting of Optimal Quota-Constrained Graph Factors — A multiplicity-normalized matching reduction and a two-partition hardness boundary | 5 |
| [rank_interaction_counting](RESULTS.md#rank_interaction_counting) | Subexponential exact partition functions for low-rank interaction systems | 7 |
| [signed_multicover_research](RESULTS.md#signed_multicover_research) | Subexponential Exact Counting of Minimal Dominating Sets and Minimal Multicovers — A signed, variable-linear transfer from bounded-width model counting | 5 |
| [sparse_lowrank_exact_research](RESULTS.md#sparse_lowrank_exact_research) | Subexponential exact permanents and hafnians of sparse-plus-low-rank matrices | 5 |
| [sparse_lowrank_hamiltonian](RESULTS.md#sparse_lowrank_hamiltonian) | Subexponential exact Hamiltonian-cycle sums for sparse-plus-low-rank matrices | 6 |
| [subcubic_tensor_complexity_2026-12-02](RESULTS.md#subcubic_tensor_complexity_2026-12-02) | A forbidden-minor boundary for exact tensor contraction — Complete low-exponent classification and positive-domain smooth lower bounds | 5 |
| [subexponential_exact_counting](RESULTS.md#subexponential_exact_counting) | Breaking the Exponential Barrier for Exact Graph Polynomials, Spin-Glass Partition Functions, and Linear Code Weight Enumerators | 6 |
| [submodular_flow_research](RESULTS.md#submodular_flow_research) | Approximate counting and sampling of optimal integral submodular flows — Binary capacities, convex costs, and a two-constraint hardness boundary | 6 |
| [weighted_counting_transfer](RESULTS.md#weighted_counting_transfer) | Exact weighted counting without a weight-bit blowup — Digit-sum compilation, dense hard constraints, and postselected quantum simulation | 5 |

#### Circuits, query complexity and learning

Directory: [`packages/theoretical-computer-science/circuits-query-complexity-and-learning/`](packages/theoretical-computer-science/circuits-query-complexity-and-learning/). 21 packages.

| Package | Paper | Results |
| --- | --- | ---: |
| [ai_theorem_consequences_2026-12-01](RESULTS.md#ai_theorem_consequences_2026-12-01) | A superlinear circuit lower bound for $`\mathsf{E}^{\mathsf{NP}}`$ from sub-exponential satisfiability / Erdős's equal-gcd problem and the sunflower base | 15 |
| [ambiguity_gate_complexity](RESULTS.md#ambiguity_gate_complexity) | Superlinear lower bounds for circuits with bounded-ambiguity existential gates Signed witness-subset compilation and a uniform width–ambiguity tradeoff | 9 |
| [asymptotic_complexity_research_2026-12-02_2](RESULTS.md#asymptotic_complexity_research_2026-12-02_2) | New complexity consequences of the ProveIt theorem collection — Random-access space simulation, sharp tensor exponents, and smooth computation / A Two-Thirds Space Exponent for Random-Access Computation — Serial memory replay, multidimensional locality, and a sharp movement-profile optimization / Exact smooth computation is almost nowhere cheap — Permanent lower bounds, continuous superposition, and a quantitative derivative barrier / A sharp parity law for tensor-network complexity — Every maximum degree, arbitrary bond dimensions, and linear workspace | 19 |
| [binary_information_channels_2026-12-03](RESULTS.md#binary_information_channels_2026-12-03) | A Universal Sharp Binary-Information Contraction Law — Symmetric channels, comonotone noise, and exact rigidity | 12 |
| [coin_degree_research](RESULTS.md#coin_degree_research) | Beyond the square-root barrier: exact-degree coin discrimination and noise-resistant Boolean renormalization | 4 |
| [deletion_population_research](RESULTS.md#deletion_population_research) | Near-exponential barriers to population recovery from polynomially many traces per individual — An exact tensor-product testing law and a grouped-sampling transition | 11 |
| [dense_cnf_gate_complexity](RESULTS.md#dense_cnf_gate_complexity) | Dense-CNF gates do not evade superlinear circuit lower bounds — A signed compilation and an adaptive width–gate tradeoff | 7 |
| [dense_mixed_circuit_research](RESULTS.md#dense_mixed_circuit_research) | Exact counting and superlinear lower bounds for dense mixed-basis Boolean circuits | 7 |
| [exact_degree_statistical_information](RESULTS.md#exact_degree_statistical_information) | Exact degree versus statistical information: a finite certificate, optimal unknown-bias estimation, and sequential simulation lower bounds | 7 |
| [finite_characteristic_complexity_2026-12-02](RESULTS.md#finite_characteristic_complexity_2026-12-02) | Derandomization in Small Characteristic and Ordered Nonabelian Constraints — From Hamiltonian-cycle circuit lower bounds to general Pfaffian networks | 8 |
| [finite_spectrum_circuit_bounds](RESULTS.md#finite_spectrum_circuit_bounds) | Superlinear lower bounds for finite-spectrum counting and quantum circuits — Exact moments, polynomial decoding, and succinct witness verification | 6 |
| [inverse_fisher_population_recovery_2026-12-03](RESULTS.md#inverse_fisher_population_recovery_2026-12-03) | A sharp inverse-Fisher law for population recovery — Removing polynomial losses and optimizing correlated observations | 9 |
| [ising_query_phase_transition_2026-12-03](RESULTS.md#ising_query_phase_transition_2026-12-03) | Two sharp thresholds for exact Ising sampling on trees — Sparse adaptive queries, fractional-moment obstructions, and quantitative approximation | 11 |
| [noisy_channel_minimax_2026-12-03](RESULTS.md#noisy_channel_minimax_2026-12-03) | The sharp minimax law for finite noisy channels — All-direction Bayesian lower bounds, inverse Fisher geometry, and an exponential separation at identical one-bit information | 6 |
| [normalization_query_phase_diagram_2026-12-01](RESULTS.md#normalization_query_phase_diagram_2026-12-01) | Optimal query exponents for log-concave normalization — A product sampling reduction and a curvature–accuracy phase diagram | 7 |
| [ordered_matrix_testing](RESULTS.md#ordered_matrix_testing) | Exponential Adaptivity Gaps in Ordered Matrix Property Testing — From rare forbidden copies to arbitrary nonadaptive queries | 6 |
| [pit-from-permanent-hardness](RESULTS.md#pit-from-permanent-hardness) | Deterministic identity testing in time $`2^{n^{o(1)}}`$ for arithmetic circuits and for the closure of $`\mathsf{VP}`$ | 10 |
| [projective_signrank_2026-12-02](RESULTS.md#projective_signrank_2026-12-02) | The sharp sign-rank exponent of finite projective incidence — Higher-rank block localization and a weighted sharpness law | 6 |
| [quantitative_fourier_degree_research](RESULTS.md#quantitative_fourier_degree_research) | Quantitative Violations of the Square-Root Fourier Degree Bound — Fixed-batch amplification and a two-parameter dimension–degree law | 5 |
| [signrank_extension_fields_2026-12-02](RESULTS.md#signrank_extension_fields_2026-12-02) | Closing the sign-rank exponent gap over finite extension fields — Polynomial remainder tests, optimal exponents in growing extension degree, and a small-height transfer | 6 |
| [spectral_population_recovery_2026-12-02](RESULTS.md#spectral_population_recovery_2026-12-02) | The spectral-trace law for noisy population recovery — Closing an exponential minimax gap for product binary experiments | 6 |

#### Games, optimization and undecidability

Directory: [`packages/theoretical-computer-science/games-optimization-and-undecidability/`](packages/theoretical-computer-science/games-optimization-and-undecidability/). 13 packages.

| Package | Paper | Results |
| --- | --- | ---: |
| [ai_math_research](RESULTS.md#ai_math_research) | A singly exponential determinant bound for primitive integer relations — Graver norms, bounded integer programs, and lattice normalization / Recovering lattice isometries | 15 |
| [asymptotic_complexity_2026-12-02_2](RESULTS.md#asymptotic_complexity_2026-12-02_2) | Sharp amortization constants and certified polynomial-time stochastic games — Two advances in asymptotic complexity derived from the ProveIt theorem collection | 7 |
| [asymptotic_complexity_barriers_2026-12-02](RESULTS.md#asymptotic_complexity_barriers_2026-12-02) | Convex Mixing Cannot Shorten Local Face Search — Exact reachability and superpolynomial depth for Euclidean projection / Computing Asymptotic Algebraic Complexity Is Hard — Exact counting and approximation hardness for convolution on elementary two-step nilpotent groups / Two Barriers in Asymptotic Complexity — Counting the optimal cost of convolution, and the depth of local convex optimization | 14 |
| [elliptope_rank_gap_2026-12-02](RESULTS.md#elliptope_rank_gap_2026-12-02) | The two–three rank barrier in rational correlation matrices — Undecidability inside strictly feasible spectrahedra with explicit local certificates | 5 |
| [exact_parametric_stochastic_games](RESULTS.md#exact_parametric_stochastic_games) | Exact Parametric Stochastic Games with Polynomial Delay — An output-sensitive continuation theorem from a polynomial-time game solver | 4 |
| [geometric_sdp_lower_bounds](RESULTS.md#geometric_sdp_lower_bounds) | Exponential SDP lower bounds for matching on a line and a one-unit transition for Euclidean TSP | 5 |
| [rational_optimal_policy_threshold](RESULTS.md#rational_optimal_policy_threshold) | The Four-Stage Threshold for Rational Optimal Policies — Exact arithmetic undecidability in blind finite-horizon control, and the affine geometry of cubic optima | 6 |
| [rational_team_games](RESULTS.md#rational_team_games) | Undecidable Rational Symmetric Equilibria in Four-Player Team Games — Full support, near-uniformity, explicit real equilibria, and fractal rational loci | 5 |
| [regular_graph_sdp_threshold](RESULTS.md#regular_graph_sdp_threshold) | A Sharp Semidefinite Complexity Threshold for Regular-Graph Polytopes — Robust cut-parity relaxations, matching faces, and efficient exact sampling | 5 |
| [subquadratic_determinant_ilp_2026-12-01](RESULTS.md#subquadratic_determinant_ilp_2026-12-01) | Subquadratic determinant dependence in integer programming — An exact convolution transfer through short lattice quotients | 4 |
| [three_player_equilibrium](RESULTS.md#three_player_equilibrium) | The Three-Player Threshold for Rational Symmetric Nash Equilibria — Undecidability in anonymous common-payoff games, with a known real equilibrium | 6 |
| [three_player_team_games](RESULTS.md#three_player_team_games) | The Three-Player Threshold for Rational Symmetric Nash Equilibria — Cubic team-game universality with rational interiority and nearly uniform real equilibria | 7 |
| [welfare_optimization_threshold](RESULTS.md#welfare_optimization_threshold) | The Four-Player Threshold for Rational Welfare Optimization — Effective cubic closures, quartic universality, and undecidability with a known rational optimum | 5 |

#### Algebraic and number-theoretic algorithms

Directory: [`packages/theoretical-computer-science/algebraic-and-number-theoretic-algorithms/`](packages/theoretical-computer-science/algebraic-and-number-theoretic-algorithms/). 7 packages.

| Package | Paper | Results |
| --- | --- | ---: |
| [deterministic_global_rigidity](RESULTS.md#deterministic_global_rigidity) | Deterministic recognition of generic global rigidity — in time $`\exp\exp(O(\sqrt{\log n}\,\log\log n))=2^{n^{o(1)}}`$ | 6 |
| [deterministic_roots_2026-12-02](RESULTS.md#deterministic_roots_2026-12-02) | Deterministic square roots and cube roots modulo a prime in quasi-quadratic time | 3 |
| [finite_fields_deterministic_2026-12-02](RESULTS.md#finite_fields_deterministic_2026-12-02) | Finite fields in deterministic polynomial time — Irreducible polynomials, nonresidues and factoring over extension fields from catalogued factorization over prime fields | 6 |
| [gram_and_transport_research_2026-11-30](RESULTS.md#gram_and_transport_research_2026-11-30) | Recovering every integral Gram realization — Quantum algorithms at small determinant and codimension / Sharp truncation growth for simultaneous Euclidean couplings | 8 |
| [integer_poly_factoring_2026-12-02](RESULTS.md#integer_poly_factoring_2026-12-02) | Exact meet-in-the-middle recombination for integer polynomial factorization — A degree-sensitive precision bound, a deterministic bucket algorithm, and the limits of optimality | 5 |
| [integral_sums_of_squares_research](RESULTS.md#integral_sums_of_squares_research) | A determinant-parameter quantum algorithm for integral sums of squares | 4 |
| [prime_pattern_complexity](RESULTS.md#prime_pattern_complexity) | Exact prime patterns and large-factor profiles in subpower time — From arithmetic counting packages to Goldbach counts, joint smoothness, and Farey random access | 12 |

### Dynamical systems and ergodic theory

Directory: [`packages/dynamical-systems-and-ergodic-theory/`](packages/dynamical-systems-and-ergodic-theory/). 3 packages.

| Package | Paper | Results |
| --- | --- | ---: |
| [octic_billiard_research_2026-12-02](RESULTS.md#octic_billiard_research_2026-12-02) | The rational four-bounce problem for nearly spherical algebraic billiards — A sharp period spectrum and an everywhere local arithmetic obstruction | 5 |
| [quadratic_dynamics_research](RESULTS.md#quadratic_dynamics_research) | Diophantine universality in reversible quadratic dynamics — One-translation families, smooth fixed schemes, and symplectic undecidability | 8 |
| [symplectic_periodic_points_research](RESULTS.md#symplectic_periodic_points_research) | The quadratic threshold for rational periodic points — Undecidability in reversible symplectic dynamics with a spherical nonwandering set | 10 |

### Combinatorics

Directory: [`packages/combinatorics/`](packages/combinatorics/). 41 packages.

| Package | Paper | Results |
| --- | --- | ---: |
| [adaptive_arithmetic_ramsey](RESULTS.md#adaptive_arithmetic_ramsey) | A larger adaptive obstruction window for sparse arithmetic Ramsey theory — Flexible blocking pairs, closed triangle-witness components, and an improved polynomial exponent | 3 |
| [anchored_spherical_ramsey](RESULTS.md#anchored_spherical_ramsey) | Three free vertices on algebraic spheres — A sharp anchored Euclidean Ramsey theorem, rigidity, and minimal obstructions | 5 |
| [boolean_cube_variance](RESULTS.md#boolean_cube_variance) | Prescribing Hamming weights in Boolean cube cells | 3 |
| [canonical_gcd_ramsey](RESULTS.md#canonical_gcd_ramsey) | The exact canonical equal-GCD Ramsey exponent — Color markers, simultaneous colorings, and a mixed sunflower capacity | 6 |
| [canonical_gcd_ramsey_2026-12-02](RESULTS.md#canonical_gcd_ramsey_2026-12-02) | Sharp canonical equal-GCD Ramsey thresholds and the many-coloring transition | 8 |
| [canonical_gcd_ramsey_research](RESULTS.md#canonical_gcd_ramsey_research) | Sharp canonical equal-GCD Ramsey thresholds and a two-parameter sunflower capacity | 9 |
| [cube_variance_asymptotics_2026-12-01](RESULTS.md#cube_variance_asymptotics_2026-12-01) | All-order variance asymptotics on the Boolean cube — An exact polynomial duality, an algebraic six-level constant, and a sharp symmetry penalty | 8 |
| [elliptic_ramsey_and_related_results](RESULTS.md#elliptic_ramsey_and_related_results) | Elliptic Ramsey configurations, Fourier extrema, and structured permanents / A fixed rank-one perturbation of symmetric circulants encodes the permanent / Elliptic curves inside the moduli of Euclidean Ramsey sets / Small primes with prescribed character values and Hamming errors | 13 |
| [endpoint_ramsey_threshold](RESULTS.md#endpoint_ramsey_threshold) | A sharp threshold for endpoint arithmetic Ramsey obstructions — Clique witnesses, geometric collision bounds, and adaptive quantifier separation | 4 |
| [equitable_spectral_design](RESULTS.md#equitable_spectral_design) | Equitable spectral designs at every large scale — Sharp binary circulants with prescribed nullspaces, and globally optimal designs from disconnected blocks | 9 |
| [euclidean_fractal_ramsey](RESULTS.md#euclidean_fractal_ramsey) | Euclidean and Fractal Ramsey Theory from the All-Dimensional Falconer Theorem: Countable Colorings, Canonical Distance Progressions, and Projections | 8 |
| [flag_ramsey_transfer](RESULTS.md#flag_ramsey_transfer) | An ordered-container transfer for multicolor off-diagonal Ramsey numbers | 4 |
| [fractal_euclidean_ramsey](RESULTS.md#fractal_euclidean_ramsey) | Fractal Euclidean Ramsey Theory and Distance-Set Partition Regularity | 4 |
| [independent_phase_ramsey_exact_threshold](RESULTS.md#independent_phase_ramsey_exact_threshold) | The exact maximum of independent two-phase Euclidean Ramsey samples — Confluent interpolation and a nineteenth-point decision criterion | 5 |
| [independent_rotation_ramsey_2026-12-02](RESULTS.md#independent_rotation_ramsey_2026-12-02) | Independent rotations and a sharp sampling-dependent Euclidean Ramsey threshold | 5 |
| [independent_rotation_ramsey_sharp_thresholds](RESULTS.md#independent_rotation_ramsey_sharp_thresholds) | Sharp Ramsey thresholds for independent rotations — A confluence method and exact polynomial rank certificates | 5 |
| [mixed_ramsey_research](RESULTS.md#mixed_ramsey_research) | Sharp logarithmic exponents for mixed multicolour Ramsey numbers | 2 |
| [multiparameter_euclidean_ramsey](RESULTS.md#multiparameter_euclidean_ramsey) | The multiparameter Euclidean Ramsey phase diagram — Generic thresholds in dimensions two through six, and the sharp corank-one transition in every dimension | 4 |
| [quasipolynomial_ramsey_bounds](RESULTS.md#quasipolynomial_ramsey_bounds) | Quasipolynomial Van der Waerden Numbers, Tower-Free Brauer and Rado Bounds, and Canonical Ramsey Thresholds | 7 |
| [ramsey-circle](RESULTS.md#ramsey-circle) | Quadratic images and sharp thresholds for Ramsey sets on a circle | 10 |
| [ramsey-multiplicity](RESULTS.md#ramsey-multiplicity) | Ramsey multiplicity from the Sidorenko exponent | 6 |
| [ramsey_finite_core](RESULTS.md#ramsey_finite_core) | Finite cores and maximal Euclidean Ramsey families — Countability, cardinal extraction, and a sharp five-anchor classification on a circle | 9 |
| [ramsey_five_anchor_rigidity](RESULTS.md#ramsey_five_anchor_rigidity) | Five-anchor rigidity for Euclidean Ramsey sets on a circle — An exact two-block classification, sharpness, and anchored minimal obstructions | 4 |
| [ramsey_frequency_threshold](RESULTS.md#ramsey_frequency_threshold) | Exact Euclidean Ramsey thresholds for sampled trigonometric moment curves | 6 |
| [ramsey_helly_research](RESULTS.md#ramsey_helly_research) | The sharp Helly number of Euclidean Ramsey configurations — A generic one-parameter threshold, dense extremal sets, and an effective finite-jet test | 7 |
| [ramsey_jet_hierarchy](RESULTS.md#ramsey_jet_hierarchy) | The Higher-Order Obstruction Hierarchy for Euclidean Ramsey Sets — Sharp moment laws and effective recognition on rational curves | 5 |
| [ramsey_link_profiles](RESULTS.md#ramsey_link_profiles) | Ramsey graphs with prescribed clique-link budgets — A simultaneous phase diagram and chordal counting rigidity | 4 |
| [ramsey_metric_universality](RESULTS.md#ramsey_metric_universality) | Universality of Euclidean Ramsey metric cones — Linear sections, polyhedral realization, and spherical affine rigidity | 8 |
| [ramsey_orbit_exact_2026-12-02](RESULTS.md#ramsey_orbit_exact_2026-12-02) | Symmetry is the only obstruction at the critical size — An exact Euclidean Ramsey classification for two independent rotations | 4 |
| [ramsey_phase_extension](RESULTS.md#ramsey_phase_extension) | Generic Euclidean Ramsey thresholds in every dimension — Rotated simplices, maximal rank, and obstructions of almost full parameter rank | 6 |
| [ramsey_quantifier_gap](RESULTS.md#ramsey_quantifier_gap) | A polynomial separation between fixed and adaptive arithmetic Ramsey problems — Independent progressions in clique-free graphs on sparse random sets | 6 |
| [ramsey_recognition_research](RESULTS.md#ramsey_recognition_research) | The exact information complexity of Euclidean Ramsey recognition — A second-jump threshold, local Borel completeness, and the six-dimensional locus of Ramsey circle configurations | 7 |
| [ramsey_spectrahedral](RESULTS.md#ramsey_spectrahedral) | Spectrahedral universality in Euclidean Ramsey theory — Encoding arbitrary semidefinite constraints by finite spherical configurations | 5 |
| [ramsey_spectrahedral_universality](RESULTS.md#ramsey_spectrahedral_universality) | Spectrahedral Universality in Euclidean Ramsey Theory — Exact semidefinite geometry from finite spherical configurations | 6 |
| [ramsey_uniform_jet_bound](RESULTS.md#ramsey_uniform_jet_bound) | Degree-independent jet bounds for Euclidean Ramsey configurations — A uniform theorem for coordinate fields of transcendence degree one | 5 |
| [sharp_common_core_research_2026-11-28](RESULTS.md#sharp_common_core_research_2026-11-28) | Sharp common-core stability — Optimal repair of near-extremal subspace arrangements | 5 |
| [sidorenko_expander_amplification](RESULTS.md#sidorenko_expander_amplification) | A universal expander amplification of Sidorenko counterexamples — Fixed regular witnesses, linear edit resilience, and uniform failure of forcing | 2 |
| [sparse_canonical_ramsey](RESULTS.md#sparse_canonical_ramsey) | Sparse Canonical Ramsey Theory from Quasipolynomial Szemerédi and Fixed-Base Sunflower Bounds | 8 |
| [sparse_szemeredi_research](RESULTS.md#sparse_szemeredi_research) | Quantitative Sparse Szemerédi Theorems — A two-scale transfer, supersaturation, and weighted random Erdős recurrence | 7 |
| [spectrahedral_ramsey_universality](RESULTS.md#spectrahedral_ramsey_universality) | Spectrahedral universality in Euclidean Ramsey theory — Rational unit-sphere realizations, strict feasibility, and arbitrary semidefinite cones | 5 |
| [triforce_ramsey_research](RESULTS.md#triforce_ramsey_research) | The correction factor in many-color Ramsey multiplicity — An extraction theorem, the Ruzsa–Szemerédi problem, and quantitative simplex removal | 6 |

### Algebra

Directory: [`packages/algebra/`](packages/algebra/). 6 packages.

| Package | Paper | Results |
| --- | --- | ---: |
| [hadamard_rank_allocation](RESULTS.md#hadamard_rank_allocation) | The exact Hadamard rank-budget frontier — A solution of the restricted-cut hierarchy for dyadic tensor products | 10 |
| [partial_transpose_rank](RESULTS.md#partial_transpose_rank) | Sharp partial-transpose rank tradeoffs | 11 |
| [restricted_crossing_research](RESULTS.md#restricted_crossing_research) | Restricted transversal decompositions of identity tensors — A sharp missing-cut theorem, rank-budget tradeoffs, and fusion laws | 8 |
| [simultaneous_crossing_law_2026-11-30](RESULTS.md#simultaneous_crossing_law_2026-11-30) | Simultaneous Crossing Decompositions over Every Field — A restricted Fock construction and a sharp weighted rank law | 5 |
| [tensor_rank_allocation_2026-12-01](RESULTS.md#tensor_rank_allocation_2026-12-01) | Sharp allocation laws for partial-transpose rank — Exact constrained frontiers, a Perron eigenvalue obstruction, and the limits of a two-stage construction | 4 |
| [uncrossing_few_cut_types](RESULTS.md#uncrossing_few_cut_types) | Uncrossing wires with few cut types — Simultaneous pieces, a semidefinite bound and Hadamard families | 11 |

### Probability and statistical mechanics

Directory: [`packages/probability-and-statistical-mechanics/`](packages/probability-and-statistical-mechanics/). 19 packages.

| Package | Paper | Results |
| --- | --- | ---: |
| [anisotropic_gaussian_propeller](RESULTS.md#anisotropic_gaussian_propeller) | The anisotropic Gaussian propeller — A sharp two–three cell transition, an exact covariance region, and a cubic finite-noise instability | 5 |
| [anisotropic_propeller_research](RESULTS.md#anisotropic_propeller_research) | An anisotropic Gaussian propeller law — An exact spectral threshold, optimal partitions, and a cubic noise-stability gain | 5 |
| [binary_convolution_research](RESULTS.md#binary_convolution_research) | Binary convolution under arbitrary nuisance — Sharp noise loss, determinant asymptotics, and boundary estimates from real ultraflat polynomials | 8 |
| [bipartite_tempering_research](RESULTS.md#bipartite_tempering_research) | Uniform entropy barriers for graph-pattern penalties — A bipartite first-order transition that survives replica exchange | 9 |
| [critical_stick_intersections](RESULTS.md#critical_stick_intersections) | Critical intersections of random stick sums — A complete boundary theorem, common divisor exponents, and rare macroscopic coincidences in random permutations | 13 |
| [crossfield_consequences_2026-12-01](RESULTS.md#crossfield_consequences_2026-12-01) | Six cross-field consequences of the ProveIt theorem catalog — Ground states, planar boundaries, hyperbolic volumes, Tate classes, bosonic capacities and free group factors | 14 |
| [four_state_critical_scaling_2026-11-30](RESULTS.md#four_state_critical_scaling_2026-11-30) | Finite-size Gaussian laws and sharp repetition costs for four-state tree broadcasting | 4 |
| [gaussian_parity_research_2026-12-02](RESULTS.md#gaussian_parity_research_2026-12-02) | Gaussian parity correlations: sharp rigidity and hidden permanent complexity — Exact extremizers, quantitative stability, and hardness at near-independence | 9 |
| [hidden_common_noise_research](RESULTS.md#hidden_common_noise_research) | Sharp One-Bit Information Bounds for Hidden Common Noise — Convex entropy radii, equality cases, and fractional resampling | 7 |
| [integer_gaussian_recovery_2026-12-01](RESULTS.md#integer_gaussian_recovery_2026-12-01) | Optimal Sample Complexity for Integer Gaussian Source Recovery — A sharp stability radius, a complete minimax rate, and efficient recovery with a known causal order | 11 |
| [ising_locality_and_smooth_volume_2026-11-30](RESULTS.md#ising_locality_and_smooth_volume_2026-11-30) | An inverse-radius obstruction to local sampling at the tree Ising reconstruction threshold / Exact Volume Complexity Arbitrarily Close to a Euclidean Ball — A direct permanent encoding in analytic strictly convex bodies | 7 |
| [proveit_memory_and_intermittency_2026-12-01](RESULTS.md#proveit_memory_and_intermittency_2026-12-01) | Two extensions of the ProveIt theorem collection — Random-density intermittency and a hierarchy of graph memory times / A saturation transition for arithmetic collisions — Exact environment moments, heavy tails of random density norms, and a two-branch large-deviation law / A hierarchy of noise scales for minimally sensitive graph and hypergraph properties | 13 |
| [reconstruction_and_bath_research_2026-12-01](RESULTS.md#reconstruction_and_bath_research_2026-12-01) | Gamma universality and infinite mean observation cost in disordered tree reconstruction — A weak-disorder theorem for four-state broadcasting / A sharp correlation threshold for communication through thermal qubit baths | 7 |
| [research_theorems_2026-11-30](RESULTS.md#research_theorems_2026-11-30) | Integer Structure Makes Gaussian Causality Identifiable — Exact polynomial-time discovery, lattice unmixing, and a sharp stability gap / Computably Enumerable Degrees in Finite-Mode Thermal Equilibrium — A degree-seven polynomial realization with a fixed vacuum, fixed energy levels, and unit spectral gap | 14 |
| [robust_integer_unmixing_2026-12-03](RESULTS.md#robust_integer_unmixing_2026-12-03) | Optimal Robust Integer Unmixing: A Sharp Moment–Contamination Phase Diagram | 4 |
| [sharp_random_rank_laws](RESULTS.md#sharp_random_rank_laws) | Sharp Rank-Deficiency Laws Under Independent Random Observations — Symmetric cores, two-dimensional kernels, and weak positive-semidefinite regularization | 8 |
| [sharp_reverse_entropy_research_2026-12-01](RESULTS.md#sharp_reverse_entropy_research_2026-12-01) | Sharp Finite-Sum Reverse Entropy Power — Exact asymptotics and the structure of extremizing arrays | 9 |
| [sparse_reconstruction_2026-11-30](RESULTS.md#sparse_reconstruction_2026-11-30) | Sparse observations on noisy trees — Sharp budgets, exact capacity selection, and an iterated-logarithm phase boundary | 6 |
| [transport_regularity_research](RESULTS.md#transport_regularity_research) | A sharp temporal regularity threshold | 6 |

### Group theory

Directory: [`packages/group-theory/`](packages/group-theory/). 2 packages.

| Package | Paper | Results |
| --- | --- | ---: |
| [nilpotent_representation_gap](RESULTS.md#nilpotent_representation_gap) | The undecidable three–four gap in nilpotent representation theory — Integral Heisenberg retracts, profinite local–global failure, and rank-one matrix spaces | 5 |
| [simple_group_dichotomy_research](RESULTS.md#simple_group_dichotomy_research) | A single simple group with a sharp characteristic dichotomy — Universal embeddings, local shift absorption, and a quantitative support bound | 18 |

### Mathematical physics

Directory: [`packages/mathematical-physics/`](packages/mathematical-physics/). 21 packages.

| Package | Paper | Results |
| --- | --- | ---: |
| [arithmetically_universal_relaxation_spectra](RESULTS.md#arithmetically_universal_relaxation_spectra) | Arithmetically universal relaxation spectra — Exact low-energy multiplicities, second-level gap undecidability, and computable equilibrium on a fixed decorated lattice | 5 |
| [chern_computability](RESULTS.md#chern_computability) | The computability hierarchy of gapped ground-state topology — A universal degree-five bosonic realization of limit-computable Chern numbers | 8 |
| [complex_temperature_singularities](RESULTS.md#complex_temperature_singularities) | Programmable complex-temperature singularities in computable polynomial oscillator systems — Exact effective classification, smooth Hagedorn boundaries, and second-jump analytic continuation | 3 |
| [gapped_polynomial_thermodynamics_2026-11-30](RESULTS.md#gapped_polynomial_thermodynamics_2026-11-30) | A gapped polynomial Hamiltonian with noncomputable thermal equilibrium — A degree-six sum-of-squares consequence of single-fold Diophantine representations | 9 |
| [hagedorn_threshold_research](RESULTS.md#hagedorn_threshold_research) | A second-jump Hagedorn temperature in a fixed polynomial oscillator system — Exact realization, effective compactness, and the arithmetical hierarchy of thermal convergence | 12 |
| [matching_channel_research](RESULTS.md#matching_channel_research) | Vanishing-information channels with exponentially large exact quantum message dimension — A matching-cut construction, a fractional-matching capacity law, and a sharp noise scale on high-girth cubic graphs | 5 |
| [minimax_bosonic_networks_2026-12-01](RESULTS.md#minimax_bosonic_networks_2026-12-01) | Exact Minimax Entropy and Correlation in Passive Bosonic Networks — Thermal saddle points, majorization design, and a quantitative advantage of phase control | 13 |
| [noncomputable_thermal_equilibrium](RESULTS.md#noncomputable_thermal_equilibrium) | Noncomputable thermal equilibrium in a fixed gapped polynomial system — A spectral realization theorem from single-fold Diophantine representations | 13 |
| [numerical_hardness_and_spin_currents_2026-12-01](RESULTS.md#numerical_hardness_and_spin_currents_2026-12-01) | Sharp kinetic energy with matrix currents — Exact current elimination, singular densities, and equality cases in one dimension / Border Hardness Forces Numerical Anti-Concentration — Adaptive, randomized arithmetic approximation of the permanent | 14 |
| [polynomial_gibbs_trace_2026-11-30](RESULTS.md#polynomial_gibbs_trace_2026-11-30) | Quintic Gibbs ensembles with prescribed computability — Known ground states, an exact spectral gap, and halting-complete thermal probabilities | 10 |
| [programmable_hagedorn_temperatures](RESULTS.md#programmable_hagedorn_temperatures) | Programmable Hagedorn temperatures with computable spectra — A sharp computability classification for fixed-mode polynomial Hamiltonians | 8 |
| [proved_extensions_rank_and_recombination](RESULTS.md#proved_extensions_rank_and_recombination) | Three entropy scales in biased quantum recombination — Exact contraction, three Gaussian transition windows, and the crossover from balanced to biased donors / A two-scale law for elliptic ranks across multiquadratic subfields — Exact subfield censuses, a complete total-rank spectrum, and simultaneous arithmetic realization | 14 |
| [proveit_holonomy_and_quantum_queries_2026-12-01](RESULTS.md#proveit_holonomy_and_quantum_queries_2026-12-01) | Exact fermionic kinetic energy on a ring — Arbitrary density profiles, a sharp Pauli threshold, Fermi parity, and an obstruction to local formulas / Exact query complexity for irreducible permutation oracles — Universal tensor squares, exact discrimination, and an exponential tradeoff for unqueried ancillas | 16 |
| [proveit_new_results_2026-12-01](RESULTS.md#proveit_new_results_2026-12-01) | Sharp curvature costs and exact shell filling for noncommuting matrix currents / Optimal observation budgets in weakly disordered tree reconstruction — Polynomial averaged errors, a sharp allocation formula, and a three-regime cost transition | 13 |
| [quantum_decorrelation_2026-11-28](RESULTS.md#quantum_decorrelation_2026-11-28) | The exact copy cost of erasing quantum correlations — A sharp minimax theorem and the finite-time profile of random recombination | 11 |
| [quantum_recombination_phase_transition](RESULTS.md#quantum_recombination_phase_transition) | Two scales of quantum decorrelation — A sharp entanglement threshold, a universal cut-size transition, and the entropy spectrum of weighted recombination | 10 |
| [rational_product_ground_states](RESULTS.md#rational_product_ground_states) | Undecidable rational product ground states on planar subcubic quantum systems — Fixed seven-dimensional sites, a finite projector alphabet, and exact local–global separation | 5 |
| [schur_photon_complexity](RESULTS.md#schur_photon_complexity) | Symmetry, entanglement depth, and the cost of a photon coincidence | 14 |
| [thermal_moment_transition](RESULTS.md#thermal_moment_transition) | Computable thermal equilibrium with halting-complete moments — Exact temperature thresholds, noncomputable response derivatives, and a quintic bosonic realization | 4 |
| [three_layers_and_unit_circle](RESULTS.md#three_layers_and_unit_circle) | The support of depth-three linear optics / Simultaneous generators on the rational unit circle | 7 |
| [turing_complete_bosonic_thermodynamics_2026-11-30](RESULTS.md#turing_complete_bosonic_thermodynamics_2026-11-30) | Turing-complete thermodynamics in fixed-degree bosonic systems — A realization theorem from single-fold Diophantine representations | 4 |

### Functional analysis

Directory: [`packages/functional-analysis/`](packages/functional-analysis/). 2 packages.

| Package | Paper | Results |
| --- | --- | ---: |
| [numerical_range_all_order_traces](RESULTS.md#numerical_range_all_order_traces) | All-Order Numerical-Range Trace Measures, Global Carleman–Fredholm Determinants, and Sharp Nonnormal Constants | 5 |
| [numerical_range_trace_measures_2026-12-01](RESULTS.md#numerical_range_trace_measures_2026-12-01) | Hilbert–Schmidt perturbation bounds and numerical-range trace measures — One constant at every order, and even-order trace formulas for arbitrary bounded nonnormal operators | 10 |

### Differential geometry

Directory: [`packages/differential-geometry/`](packages/differential-geometry/). 2 packages.

| Package | Paper | Results |
| --- | --- | ---: |
| [torus_nesting_research](RESULTS.md#torus_nesting_research) | Nested optimal shapes on the cubic three-torus | 10 |
| [weak_repulsion_torus_2026-11-30](RESULTS.md#weak_repulsion_torus_2026-11-30) | Weak repulsion contracts the tube phase — A global transition theorem on the cubic three-torus | 7 |

### Partial differential equations

Directory: [`packages/partial-differential-equations/`](packages/partial-differential-equations/). 1 package.

| Package | Paper | Results |
| --- | --- | ---: |
| [fluid_averages_research](RESULTS.md#fluid_averages_research) | Undecidable, convergent Lagrangian time averages in one smooth forced Navier–Stokes flow | 3 |
