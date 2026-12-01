# Incoming research packets

This directory holds 107 research packets as delivered, one directory per
packet. Each was a `.zip` archive; the archive's single top-level wrapper
directory, where it had one, was dropped, and nothing else was changed. A
packet usually holds a LaTeX paper, its PDF, a delivery README, verification
code and recorded outputs.

Nothing here has been checked or formalized in ProveIt. "Proved" below means
only that the packet's paper contains a proof; it does not mean the proof has
been reviewed.

## What is listed

Every `theorem`, `proposition` and `corollary` environment in the packets'
LaTeX sources (729 statements) is listed in document order, with its
full statement, in the `results-NN.md` files that the table below links to.
The statements fill several files because GitHub renders only about 1,200
formulas on one page. Lemmas, definitions, remarks, examples and assumptions
are not listed; the line under each paper counts them.

- 694 results have a proof in their paper.
- 2 are cited in their paper without a proof there.
- 33 are imported inputs: published or upstream results that a packet
  assumes rather than proves, such as the "OpenAI family N" theorems. They are
  listed in full, under "Stated in the paper but not proved there", because the
  packet's other results depend on them. Each packet heading names its imported
  inputs.

A proof was found mechanically when a `proof` environment follows the
statement or names its label (558 results). The other 138 results
were checked by reading the paper. That check also recorded whether the proof
uses one of the packet's imported inputs, and it did for 105 of them. A note
under the result names the input.

The mechanically matched proofs were not checked for imported inputs. A
result without a note can still depend on its packet's imported inputs, and
many packets' main theorems do. Each packet's delivery README states the
packet's own assumptions.

### How the statements were produced

The statements were extracted mechanically from the LaTeX sources:

- The papers' own `\newcommand`, `\def` and `\DeclareMathOperator` macros are
  expanded.
- Inline mathematics is written as `` $`…`$ `` and displayed mathematics as a
  `math` block, so Markdown does not reinterpret formulas.
- Multi-line displays use `aligned` or `gathered`.
- A cross-reference appears as its LaTeX label in brackets, such as
  `[thm:main]`, and a citation as its BibTeX key.
- Theorem numbers are not reproduced, because they depend on the LaTeX run.
  Each statement is identified by its environment name, its optional title and
  its label instead.

A statement is the text of its environment only. Notation it uses, defined in
the paper's surrounding text, is not repeated here. The paper's PDF is the
authoritative rendering.

## Packets

| Packet | Paper | Results | File |
| --- | --- | ---: | --- |
| [ai_math_research](results-01.md#ai_math_research) | A singly exponential determinant bound for primitive integer relations — Graver norms, bounded integer programs, and lattice normalization / Recovering lattice isometries | 15 | [results-01](results-01.md) |
| [ai_math_research_extensions_2026-12-01](results-01.md#ai_math_research_extensions_2026-12-01) | Rational-point universality on nearly round algebraic spheres — An explicit degree-eight construction and its undecidability consequences / Superlinear gate lower bounds for exact and exponentially accurate quantum circuits | 7 | [results-01](results-01.md) |
| [ai_theorem_consequences_2026-12-01](results-01.md#ai_theorem_consequences_2026-12-01) | A superlinear circuit lower bound for $`\mathsf{E}^{\mathsf{NP}}`$ from sub-exponential satisfiability / Erdős's equal-gcd problem and the sunflower base | 15 | [results-01](results-01.md) |
| [algebraic_spheres_degree12](results-01.md#algebraic_spheres_degree12) | Undecidability of the Hasse principle on smooth algebraic spheres of degree twelve | 5 | [results-01](results-01.md) |
| [arithmetic_equivalence](results-01.md#arithmetic_equivalence) | Arithmetic equivalence from small primes — A Galois-closure-free effective second-moment theorem | 5 | [results-01](results-01.md) |
| [artin-real-cm](results-01.md#artin-real-cm) | The Riemann hypothesis for Artin $`L`$-functions cut out by totally real and CM fields | 12 | [results-01](results-01.md) |
| [binary_convolution_research](results-01.md#binary_convolution_research) | Binary convolution under arbitrary nuisance — Sharp noise loss, determinant asymptotics, and boundary estimates from real ultraflat polynomials | 8 | [results-01](results-01.md) |
| [bipartite_tempering_research](results-01.md#bipartite_tempering_research) | Uniform entropy barriers for graph-pattern penalties — A bipartite first-order transition that survives replica exchange | 9 | [results-01](results-01.md) |
| [boolean_cube_variance](results-01.md#boolean_cube_variance) | Prescribing Hamming weights in Boolean cube cells | 3 | [results-01](results-01.md) |
| [checkerboard-permanent](results-01.md#checkerboard-permanent) | The permanent in a single checkerboard color | 3 | [results-01](results-01.md) |
| [coin_degree_research](results-01.md#coin_degree_research) | Beyond the square-root barrier: exact-degree coin discrimination and noise-resistant Boolean renormalization | 4 | [results-01](results-01.md) |
| [common_discriminant_research](results-01.md#common_discriminant_research) | Common fundamental discriminants from three independent elliptic points and nonabelian unramified towers | 4 | [results-01](results-01.md) |
| [cube_variance_asymptotics_2026-12-01](results-01.md#cube_variance_asymptotics_2026-12-01) | All-order variance asymptotics on the Boolean cube — An exact polynomial duality, an algebraic six-level constant, and a sharp symmetry penalty | 8 | [results-01](results-01.md) |
| [cubic_class_number_clusters](results-02.md#cubic_class_number_clusters) | Arbitrary class-number contrasts in clusters of almost identical totally real cubic fields — Explicit fundamental units, disjoint ramification, and a smooth full-support joint law | 4 | [results-02](results-02.md) |
| [cubic_matching_research](results-02.md#cubic_matching_research) | Hard perfect matching on logarithmic-girth cubic graphs — Quadratic-size odd-cut-preserving projections, a sharp SDP relaxation threshold, and fast numerical evaluation | 3 | [results-02](results-02.md) |
| [degree_constrained_forests](results-02.md#degree_constrained_forests) | Rank-compressed signed tensor networks for exact degree-constrained forest counting | 6 | [results-02](results-02.md) |
| [deterministic_global_rigidity](results-02.md#deterministic_global_rigidity) | Deterministic recognition of generic global rigidity — in time $`\exp\exp(O(\sqrt{\log n}\,\log\log n))=2^{n^{o(1)}}`$ | 6 | [results-02](results-02.md) |
| [diophantine_geometry](results-02.md#diophantine_geometry) | Diophantine undecidability on smooth, everywhere locally soluble hypersurfaces — Point-preserving degree-eight and degree-five normal forms | 11 | [results-02](results-02.md) |
| [diophantine_universality_smooth_quartics](results-02.md#diophantine_universality_smooth_quartics) | Diophantine Universality on Smooth Quartics Finite integral-point undecidability beyond local and Brauer–Manin obstructions | 6 | [results-02](results-02.md) |
| [distinguishing_primes_and_binary_automata](results-02.md#distinguishing_primes_and_binary_automata) | When two number fields disagree at the fewest primes / Exponential two-way state complexity on a binary cycle with one branching transition | 4 | [results-02](results-02.md) |
| [divisor_phase_transition](results-02.md#divisor_phase_transition) | A singular-to-absolutely-continuous transition for logarithmic divisors of consecutive integers | 4 | [results-02](results-02.md) |
| [divisor_ratio_phase_transition](results-02.md#divisor_ratio_phase_transition) | A sharp density-integrability transition for divisor ratios of prime predecessors | 4 | [results-02](results-02.md) |
| [divisor_relation_laws](results-02.md#divisor_relation_laws) | A relation spectrum and a random fractal limit for divisors of prime predecessors — Consequences of the Poisson–Dirichlet law for $`p-1`$ | 8 | [results-02](results-02.md) |
| [effective_fields_undecidable_lattices](results-02.md#effective_fields_undecidable_lattices) | Effective Fields with Undecidable Intermediate-Field Lattice Realization — A fixed totally real base, effective Northcott property, and halting-complete witness bounds | 4 | [results-02](results-02.md) |
| [elliptic_lifting](results-02.md#elliptic_lifting) | Universal rational-point lifting through smooth octic hypersurfaces — Undecidability despite trivial real topology and surjective local projections | 7 | [results-02](results-02.md) |
| [elliptic_ramsey_and_related_results](results-02.md#elliptic_ramsey_and_related_results) | Elliptic Ramsey configurations, Fourier extrema, and structured permanents / A fixed rank-one perturbation of symmetric circulants encodes the permanent / Elliptic curves inside the moduli of Euclidean Ramsey sets / Small primes with prescribed character values and Hamming errors | 13 | [results-02](results-02.md) |
| [expander_cut_research](results-02.md#expander_cut_research) | Formal arithmetic hardness on every expander, despite easy evaluation over many finite fields | 4 | [results-02](results-02.md) |
| [fabius-derivatives](results-02.md#fabius-derivatives) | Three universal derivatives and an obstruction at the fourth | 6 | [results-02](results-02.md) |
| [finite_integral_points_noncomputable](results-02.md#finite_integral_points_noncomputable) | Finite Integral Point Sets of Noncomputable Size — A smooth geometrically rational family with weak approximation and local integral sections | 12 | [results-02](results-02.md) |
| [fluid_averages_research](results-02.md#fluid_averages_research) | Undecidable, convergent Lagrangian time averages in one smooth forced Navier–Stokes flow | 3 | [results-02](results-02.md) |
| [four_cycle_research](results-02.md#four_cycle_research) | Sparse Four-Cycle Counting and All-Edge Sensitivity — A deterministic exponent of $`(13-\sqrt{19})/6`$ | 3 | [results-02](results-02.md) |
| [four_state_critical_scaling_2026-11-30](results-03.md#four_state_critical_scaling_2026-11-30) | Finite-size Gaussian laws and sharp repetition costs for four-state tree broadcasting | 4 | [results-03](results-03.md) |
| [frobenius_prime_certificates](results-03.md#frobenius_prime_certificates) | Polynomial-scale prime certificates for Frobenius identities — Exact conditional moments, arithmetic equivalence, and Galois-group tests after the totally real/CM extended Riemann hypothesis | 7 | [results-03](results-03.md) |
| [gapped_polynomial_thermodynamics_2026-11-30](results-03.md#gapped_polynomial_thermodynamics_2026-11-30) | A gapped polynomial Hamiltonian with noncomputable thermal equilibrium — A degree-six sum-of-squares consequence of single-fold Diophantine representations | 9 | [results-03](results-03.md) |
| [generic_information_law](results-03.md#generic_information_law) | Optimal Generic Information from Discrete Logarithms — A Poisson–Dirichlet law at random primes | 11 | [results-03](results-03.md) |
| [geometric_sdp_lower_bounds](results-03.md#geometric_sdp_lower_bounds) | Exponential SDP lower bounds for matching on a line and a one-unit transition for Euclidean TSP | 5 | [results-03](results-03.md) |
| [gram_and_transport_research_2026-11-30](results-03.md#gram_and_transport_research_2026-11-30) | Recovering every integral Gram realization — Quantum algorithms at small determinant and codimension / Sharp truncation growth for simultaneous Euclidean couplings | 8 | [results-03](results-03.md) |
| [hidden_common_noise_research](results-03.md#hidden_common_noise_research) | Sharp One-Bit Information Bounds for Hidden Common Noise — Convex entropy radii, equality cases, and fractional resampling | 7 | [results-03](results-03.md) |
| [injective_polynomial_research](results-03.md#injective_polynomial_research) | Polynomial injections with undecidable images — Single-fold universality, efficient inversion off powers, and noncomputable inverse growth | 10 | [results-03](results-03.md) |
| [integral_sums_of_squares_research](results-03.md#integral_sums_of_squares_research) | A determinant-parameter quantum algorithm for integral sums of squares | 4 | [results-03](results-03.md) |
| [ising_locality_and_smooth_volume_2026-11-30](results-03.md#ising_locality_and_smooth_volume_2026-11-30) | An inverse-radius obstruction to local sampling at the tree Ising reconstruction threshold / Exact Volume Complexity Arbitrarily Close to a Euclidean Ball — A direct permanent encoding in analytic strictly convex bodies | 7 | [results-03](results-03.md) |
| [local_global_undecidability](results-03.md#local_global_undecidability) | Undecidable rational points on everywhere locally soluble smooth quadratic complete intersections | 5 | [results-03](results-03.md) |
| [local_inference_hardness_2026-11-30](results-03.md#local_inference_hardness_2026-11-30) | Exact local inference near the uniform assignment model — A single matching probability remains algebraically hard under symmetry, double stochasticity, and a fixed uniform diagonal | 6 | [results-03](results-03.md) |
| [local_probabilities_and_rational_rank](results-03.md#local_probabilities_and_rational_rank) | Local optical probabilities require superpolynomial smooth and algebraic computation / Undecidable Rational Orthogonal Rank with Complete Local Realizability | 11 | [results-03](results-03.md) |
| [logarithmic_girth_hardcore_circuits](results-03.md#logarithmic_girth_hardcore_circuits) | Arithmetic hardness with fast numerical evaluation on logarithmic-girth cubic bipartite graphs — A transfer theorem for the multivariate independence polynomial | 3 | [results-03](results-03.md) |
| [marked_joint_pd_proof](results-03.md#marked_joint_pd_proof) | A marked joint Poisson–Dirichlet law for consecutive integers | 5 | [results-03](results-03.md) |
| [mathematical_research_notes](results-03.md#mathematical_research_notes) | Infinitely many integral points on smooth quartics and orbit intersections with Veronese varieties / A degree-three threshold for connected correlations of stationary Gaussian squares / Which splitting laws are independent of Lucas ranks? / The exponent of many-color Ramsey multiplicity | 12 | [results-03](results-03.md) |
| [minimax_bosonic_networks_2026-12-01](results-04.md#minimax_bosonic_networks_2026-12-01) | Exact Minimax Entropy and Correlation in Passive Bosonic Networks — Thermal saddle points, majorization design, and a quantitative advantage of phase control | 13 | [results-04](results-04.md) |
| [multiquadratic_rank_patterns](results-04.md#multiquadratic_rank_patterns) | A sharp classification of minimal elliptic-curve rank patterns in real multiquadratic extensions — Boolean cubic rigidity, simultaneous realization, and full BSD in every subfield | 5 | [results-04](results-04.md) |
| [near_identity_permanent](results-04.md#near_identity_permanent) | Permanent Hardness Arbitrarily Close to the Identity — A precision separation on positive definite, symmetric, constant-diagonal stochastic matrices | 3 | [results-04](results-04.md) |
| [noncomputable_thermal_equilibrium](results-04.md#noncomputable_thermal_equilibrium) | Noncomputable thermal equilibrium in a fixed gapped polynomial system — A spectral realization theorem from single-fold Diophantine representations | 13 | [results-04](results-04.md) |
| [normalization_query_phase_diagram_2026-12-01](results-04.md#normalization_query_phase_diagram_2026-12-01) | Optimal query exponents for log-concave normalization — A product sampling reduction and a curvature–accuracy phase diagram | 7 | [results-04](results-04.md) |
| [numerical_hardness_and_spin_currents_2026-12-01](results-04.md#numerical_hardness_and_spin_currents_2026-12-01) | Sharp kinetic energy with matrix currents — Exact current elimination, singular densities, and equality cases in one dimension / Border Hardness Forces Numerical Anti-Concentration — Adaptive, randomized arithmetic approximation of the permanent | 14 | [results-04](results-04.md) |
| [partial_transpose_rank](results-04.md#partial_transpose_rank) | Sharp partial-transpose rank tradeoffs | 11 | [results-04](results-04.md) |
| [pit-from-permanent-hardness](results-04.md#pit-from-permanent-hardness) | Deterministic identity testing in time $`2^{n^{o(1)}}`$ for arithmetic circuits and for the closure of $`\mathsf{VP}`$ | 10 | [results-04](results-04.md) |
| [polynomial_gibbs_trace_2026-11-30](results-04.md#polynomial_gibbs_trace_2026-11-30) | Quintic Gibbs ensembles with prescribed computability — Known ground states, an exact spectral gap, and halting-complete thermal probabilities | 10 | [results-04](results-04.md) |
| [prime_constellation_packing](results-04.md#prime_constellation_packing) | Almost-complete packings by growing polynomial-difference grids | 7 | [results-04](results-04.md) |
| [prime_fingerprints](results-04.md#prime_fingerprints) | Small primes distinguish number fields in prescribed progressions — A normal-closure-free quantitative theorem from totally real ERH | 4 | [results-04](results-04.md) |
| [prime_polynomial_cubes](results-04.md#prime_polynomial_cubes) | Growing-dimensional polynomial Hilbert cubes of completely split primes in short intervals — A power-saving recurrence transfer from pairs to proper cubes | 5 | [results-04](results-04.md) |
| [prime_progressions_research](results-04.md#prime_progressions_research) | Prime progressions whose common difference generates every residue group — Uniform multiplicative orders for growing families of rational numbers | 5 | [results-04](results-04.md) |
| [prime_splitting_gumbel_research](results-04.md#prime_splitting_gumbel_research) | A Gumbel law for collecting all simultaneous prime-splitting patterns — An explicit squarefree-discriminant family of totally real quartic fields | 3 | [results-04](results-04.md) |
| [projection_dimension_research](results-05.md#projection_dimension_research) | Countable projection-dimension spectra and arithmetic singularity of Cantor convolutions | 8 | [results-05](results-05.md) |
| [proveit_flat_square_and_companion_theorems](results-05.md#proveit_flat_square_and_companion_theorems) | Convex geometry / A flat square that escapes every Hilbert–Schmidt ellipsoid / One list of rational squares with every infinite compact zero-dimensional accumulation space | 11 | [results-05](results-05.md) |
| [quadratic_preimage_trees](results-05.md#quadratic_preimage_trees) | How often does a prime see a prescribed quadratic preimage tree? | 6 | [results-05](results-05.md) |
| [quantile_product_research](results-05.md#quantile_product_research) | A Truly Subcubic Index for Exact Weighted Quantiles of Pairwise Matrix Sums | 5 | [results-05](results-05.md) |
| [quantum_decorrelation_2026-11-28](results-05.md#quantum_decorrelation_2026-11-28) | The exact copy cost of erasing quantum correlations — A sharp minimax theorem and the finite-time profile of random recombination | 11 | [results-05](results-05.md) |
| [quantum_energy_density_2026-12-01](results-05.md#quantum_energy_density_2026-12-01) | Subexponential approximation of quantum energy density from exact counting — Arbitrary bounded-degree interactions, vanishing density error, and explicit positive tensor states | 4 | [results-05](results-05.md) |
| [quartic_integral_points](results-05.md#quartic_integral_points) | Universal integral-point complexity on smooth quartics with weak approximation — Finite fibers, noncomputable bounds, and $`\Sigma^0_2`$\-complete finiteness | 4 | [results-05](results-05.md) |
| [ramsey-circle](results-05.md#ramsey-circle) | Quadratic images and sharp thresholds for Ramsey sets on a circle | 10 | [results-05](results-05.md) |
| [ramsey-multiplicity](results-05.md#ramsey-multiplicity) | Ramsey multiplicity from the Sidorenko exponent | 6 | [results-05](results-05.md) |
| [ramsey_frequency_threshold](results-05.md#ramsey_frequency_threshold) | Exact Euclidean Ramsey thresholds for sampled trigonometric moment curves | 6 | [results-05](results-05.md) |
| [rank_interaction_counting](results-05.md#rank_interaction_counting) | Subexponential exact partition functions for low-rank interaction systems | 7 | [results-05](results-05.md) |
| [rational_lines_undecidability](results-05.md#rational_lines_undecidability) | Locally ubiquitous lines, globally undecidable lines — Quartic graphs isomorphic to affine space and a rigid octic refinement | 4 | [results-05](results-05.md) |
| [rational_point_universality](results-05.md#rational_point_universality) | Rational-point universality on smooth, everywhere locally soluble affine hypersurfaces — Degree eight, contractible real locus, and integral points everywhere locally | 5 | [results-05](results-05.md) |
| [rational_point_universality_2](results-05.md#rational_point_universality_2) | Effective universality of rational and integral points on smooth affine schemes with everywhere good reduction | 9 | [results-05](results-05.md) |
| [reconstruction_and_bath_research_2026-12-01](results-05.md#reconstruction_and_bath_research_2026-12-01) | Gamma universality and infinite mean observation cost in disordered tree reconstruction — A weak-disorder theorem for four-state broadcasting / A sharp correlation threshold for communication through thermal qubit baths | 7 | [results-05](results-05.md) |
| [research_theorems_2026-11-30](results-05.md#research_theorems_2026-11-30) | Integer Structure Makes Gaussian Causality Identifiable — Exact polynomial-time discovery, lattice unmixing, and a sharp stability gap / Computably Enumerable Degrees in Finite-Mode Thermal Equilibrium — A degree-seven polynomial realization with a fixed vacuum, fixed energy levels, and unit spectral gap | 14 | [results-05](results-05.md) |
| [schur_photon_complexity](results-05.md#schur_photon_complexity) | Symmetry, entanglement depth, and the cost of a photon coincidence | 14 | [results-05](results-05.md) |
| [sextic-prime-densities](results-05.md#sextic-prime-densities) | How often can two sextic fields look alike? — Sharp prime-density thresholds for fixed points and splitting types | 3 | [results-05](results-05.md) |
| [sharp_common_core_research_2026-11-28](results-06.md#sharp_common_core_research_2026-11-28) | Sharp common-core stability — Optimal repair of near-extremal subspace arrangements | 5 | [results-06](results-06.md) |
| [sharp_reverse_entropy_research_2026-12-01](results-06.md#sharp_reverse_entropy_research_2026-12-01) | Sharp Finite-Sum Reverse Entropy Power — Exact asymptotics and the structure of extremizing arrays | 9 | [results-06](results-06.md) |
| [signed_multicover_research](results-06.md#signed_multicover_research) | Subexponential Exact Counting of Minimal Dominating Sets and Minimal Multicovers — A signed, variable-linear transfer from bounded-width model counting | 5 | [results-06](results-06.md) |
| [simple_group_dichotomy_research](results-06.md#simple_group_dichotomy_research) | A single simple group with a sharp characteristic dichotomy — Universal embeddings, local shift absorption, and a quantitative support bound | 18 | [results-06](results-06.md) |
| [simultaneous_crossing_law_2026-11-30](results-06.md#simultaneous_crossing_law_2026-11-30) | Simultaneous Crossing Decompositions over Every Field — A restricted Fock construction and a sharp weighted rank law | 5 | [results-06](results-06.md) |
| [simultaneous_geometric_holes](results-06.md#simultaneous_geometric_holes) | Simultaneous holes in geometric progressions | 4 | [results-06](results-06.md) |
| [simultaneous_primitive_rotations](results-06.md#simultaneous_primitive_rotations) | Simultaneous primitive roots on compact rational tori — Exact densities from the extended Riemann hypothesis for totally real and CM fields | 3 | [results-06](results-06.md) |
| [smooth_diophantine_undecidability](results-06.md#smooth_diophantine_undecidability) | Undecidability with finite integral loci on smooth rational schemes — Universal arithmetic behind everywhere soluble local projections | 4 | [results-06](results-06.md) |
| [smooth_integral_undecidability](results-06.md#smooth_integral_undecidability) | Undecidable finite integral-point sets on smooth rational quintic hypersurfaces | 4 | [results-06](results-06.md) |
| [smooth_quartic_universality](results-06.md#smooth_quartic_universality) | Computational universality in locally soluble, smooth geometrically rational quartics — Single-fold witnesses, finite integral fibers, and noncomputable counting | 6 | [results-06](results-06.md) |
| [sparse_lowrank_exact_research](results-06.md#sparse_lowrank_exact_research) | Subexponential exact permanents and hafnians of sparse-plus-low-rank matrices | 5 | [results-06](results-06.md) |
| [sparse_rational_points](results-06.md#sparse_rational_points) | Parsimonious smoothification of rational Diophantine problems — Undecidability for sparse quadratic complete intersections with surjective local projections | 4 | [results-06](results-06.md) |
| [sparse_reconstruction_2026-11-30](results-06.md#sparse_reconstruction_2026-11-30) | Sparse observations on noisy trees — Sharp budgets, exact capacity selection, and an iterated-logarithm phase boundary | 6 | [results-06](results-06.md) |
| [split_prime_cubes](results-06.md#split_prime_cubes) | Prime-polynomial Hilbert cubes of completely split primes at quadratic logarithmic discriminant height | 5 | [results-06](results-06.md) |
| [stark-cm-class-numbers](results-06.md#stark-cm-class-numbers) | Stark's class number conjecture for CM fields from a zero-free half-plane, with explicit bounds | 11 | [results-06](results-06.md) |
| [submodular_flow_research](results-06.md#submodular_flow_research) | Approximate counting and sampling of optimal integral submodular flows — Binary capacities, convex costs, and a two-constraint hardness boundary | 6 | [results-06](results-06.md) |
| [subquadratic_determinant_ilp_2026-12-01](results-06.md#subquadratic_determinant_ilp_2026-12-01) | Subquadratic determinant dependence in integer programming — An exact convolution transfer through short lattice quotients | 4 | [results-06](results-06.md) |
| [three_layers_and_unit_circle](results-06.md#three_layers_and_unit_circle) | The support of depth-three linear optics / Simultaneous generators on the rational unit circle | 7 | [results-06](results-06.md) |
| [torus_nesting_research](results-07.md#torus_nesting_research) | Nested optimal shapes on the cubic three-torus | 10 | [results-07](results-07.md) |
| [totally_real_cubic_splitting](results-07.md#totally_real_cubic_splitting) | Undecidable Totally Real Cubic Splitting — Smooth sparse quadratic complete intersections with everywhere integral local splitting | 4 | [results-07](results-07.md) |
| [transport_regularity_research](results-07.md#transport_regularity_research) | A sharp temporal regularity threshold | 6 | [results-07](results-07.md) |
| [turing_complete_bosonic_thermodynamics_2026-11-30](results-07.md#turing_complete_bosonic_thermodynamics_2026-11-30) | Turing-complete thermodynamics in fixed-degree bosonic systems — A realization theorem from single-fold Diophantine representations | 4 | [results-07](results-07.md) |
| [twist-ranks-and-split-forests](results-07.md#twist-ranks-and-split-forests) | The forest below a growing split level — A sharp threshold and a joint size and height law for quadratic preimages at primes / Perfect matchings as densities of Mordell–Weil ranks — An inverse theorem for simultaneous quadratic twists | 9 | [results-07](results-07.md) |
| [undecidable_polynomial_inversion](results-07.md#undecidable_polynomial_inversion) | Undecidable inversion of injective birational polynomial maps — Degree-five nonnegative self-maps, degree-three signed maps, and universal scalar polynomial injections | 6 | [results-07](results-07.md) |
| [universal_arithmetic_tower](results-07.md#universal_arithmetic_tower) | A universal multiquadratic tower with exact rank growth and persistent BSD defects — Simultaneous low-rank character components, effective Northcott bounds, and real/CM subfields | 3 | [results-07](results-07.md) |
| [universal_multiquadratic_tower](results-07.md#universal_multiquadratic_tower) | A universal multiquadratic tower with exact half-degree elliptic rank growth, Northcott property, and eventual BSD control | 1 | [results-07](results-07.md) |
| [weak_repulsion_torus_2026-11-30](results-07.md#weak_repulsion_torus_2026-11-30) | Weak repulsion contracts the tube phase — A global transition theorem on the cubic three-torus | 7 | [results-07](results-07.md) |
| [weighted_range_quantile_research](results-07.md#weighted_range_quantile_research) | Exact All-Pairs Orthogonal Path Queries and Bottleneck Quantiles from Rectangular Matrix Multiplication | 4 | [results-07](results-07.md) |
