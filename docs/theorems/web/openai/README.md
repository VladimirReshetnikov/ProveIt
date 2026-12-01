<a id="openai"></a>

# OpenAI: `openai/math`

**Snapshot:** commit `3344da59991ed94f9ba711217b29c1d760badfa6` (default branch `main`), inspected December 1, 2026. [Repository](https://github.com/openai/math) · [Pinned manuscript index](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/CONTENTS.md) · [Pinned formalization catalog](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/formalization.yaml).

**Coverage:** all 375 numbered result families and all 730 manuscript links in the repository index. The complete result environments from introductory, main-result, application, and consequence sections are transcribed below, with explicitly designated main results elsewhere added. Theorems, corollaries, propositions, and key lemmas directly referenced by introductory/main-result prose are also included, so advertised companion conclusions are not reduced to a single headline theorem. Where a paper has no identifiable introductory result block, its available theorem/corollary/proposition statements are included more broadly. Context and notation immediately surrounding the statements are preserved. Stable source labels replace potentially misleading regenerated theorem numbers; source links identify the original lines.

**Status:** this is a source catalog, not an independent proof audit. The repository describes manuscripts as research outputs at different stages of verification. Lean scope notes below are reproduced from the repository and distinguish full, partial, supporting, and conditional formalizations. A proof-source URL identifies the recorded source; no Lean build was run for this catalog.

**Attribution:** statement and setup excerpts are from OpenAI’s Apache-2.0-licensed repository, converted from LaTeX to Markdown. Formula content, quantifiers, hypotheses, and source labels are retained; proof text and historical discussion outside statement blocks are omitted where separable. Paper-specific cross-references link back to their definitions or to the original PDF.

## Categories

- [Number theory](number-theory/README.md) (31)
- [Algebraic and complex geometry](algebraic-and-complex-geometry/README.md) (36)
- [Real and complex analysis](real-and-complex-analysis/README.md) (16)
- [Convex and metric geometry](convex-and-metric-geometry/README.md) (15)
- [Theoretical computer science](theoretical-computer-science/README.md) (43)
- [Dynamical systems and ergodic theory](dynamical-systems-and-ergodic-theory/README.md) (12)
- [Combinatorics](combinatorics/README.md) (37)
- [Algebra](algebra/README.md) (18)
- [Probability and statistical mechanics](probability-and-statistical-mechanics/README.md) (29)
- [Mathematical logic](mathematical-logic/README.md) (6)
- [Group theory](group-theory/README.md) (14)
- [Mathematical physics](mathematical-physics/README.md) (25)
- [Operator algebras](operator-algebras/README.md) (19)
- [Topology](topology/README.md) (18)
- [Functional analysis](functional-analysis/README.md) (11)
- [Differential geometry](differential-geometry/README.md) (29)
- [Partial differential equations](partial-differential-equations/README.md) (16)

[Web catalog](../README.md)

## OpenAI family index

| Family | Result family | Manuscripts |
|---|---|---|
| 001 | [Milne’s rationality conjecture and algebraic specialization](number-theory/001-milnes-rationality-conjecture/README.md#openai-001) | 1 |
| 002 | [The full BSD formula from low Selmer corank](number-theory/002-the-full-bsd-formula-from-low-selmer/README.md#openai-002) | 3 |
| 003 | [The quasi-Riemann hypothesis](number-theory/003-the-quasi-riemann-hypothesis/README.md#openai-003) | 3 |
| 004 | [Hilbert’s tenth problem over ℚ](number-theory/004-hilberts-tenth-problem-over-q/README.md#openai-004) | 2 |
| 005 | [Irrationality of Catalan’s constant](number-theory/005-irrationality-of-catalans-constant/README.md#openai-005) | 1 |
| 006 | [Goldfeld’s conjecture: densities and mean analytic rank](number-theory/006-goldfelds-conjecture-densities-and-mean/README.md#openai-006) | 2 |
| 007 | [Ordinary two-point correlations and the corrected Elliott conjecture](number-theory/007-ordinary-two-point-correlations/README.md#openai-007) | 1 |
| 008 | [The Deligne–Drinfeld conjecture](number-theory/008-the-deligne-drinfeld-conjecture/README.md#openai-008) | 1 |
| 009 | [Function-field reconstruction from Milnor K-theory and Galois data](number-theory/009-function-field-reconstruction/README.md#openai-009) | 3 |
| 010 | [Unrestricted pro-modularity at the prime two](number-theory/010-unrestricted-pro-modularity/README.md#openai-010) | 3 |
| 011 | [Prime-factor statistics of $p-1$](number-theory/011-prime-factor-statistics/README.md#openai-011) | 3 |
| 012 | [Independent largest prime factors of consecutive integers](number-theory/012-independent-largest-prime-factors/README.md#openai-012) | 1 |
| 013 | [Ostmann’s inverse Goldbach conjecture](number-theory/013-ostmanns-inverse-goldbach-conjecture/README.md#openai-013) | 1 |
| 014 | [Restricted geometric Langlands, global Arthur enhancements, and generic Ramanujan](number-theory/014-restricted-geometric-langlands-global/README.md#openai-014) | 8 |
| 015 | [Torus-packet equidistribution in prime, quartic, and sextic degrees](number-theory/015-torus-packet-equidistribution-in-prime/README.md#openai-015) | 3 |
| 016 | [Zilber–Pink in abelian varieties and the Siegel threefold](number-theory/016-zilber-pink-in-abelian-varieties/README.md#openai-016) | 4 |
| 017 | [The irrationality exponent of π is 2](number-theory/017-the-irrationality-exponent-of-is-2/README.md#openai-017) | 1 |
| 018 | [The Margulis–Platonov conjecture over global fields](number-theory/018-the-margulis-platonov-conjecture-over/README.md#openai-018) | 2 |
| 019 | [The local p-adic section conjecture and global consequences](number-theory/019-the-local-p-adic-section-conjecture/README.md#openai-019) | 2 |
| 020 | [Squarefree quartics and power-free polynomial values](number-theory/020-squarefree-quartics-and-power-free/README.md#openai-020) | 1 |
| 021 | [A quadratic bound for Jacobsthal’s function](number-theory/021-a-quadratic-bound-for-jacobsthals/README.md#openai-021) | 1 |
| 022 | [The weak inhomogeneous Duffin–Schaeffer conjecture](number-theory/022-the-weak-inhomogeneous-duffin-schaeffer/README.md#openai-022) | 1 |
| 023 | [Patterson's first moment for cubic Gauss sums](number-theory/023-pattersons-first-moment-for-cubic-gauss/README.md#openai-023) | 1 |
| 024 | [An asymptotic formula for the number of totients](number-theory/024-an-asymptotic-formula-for-the-number/README.md#openai-024) | 1 |
| 025 | [Short Egyptian fractions](number-theory/025-short-egyptian-fractions/README.md#openai-025) | 1 |
| 026 | [Positive lower density of large prime gaps](number-theory/026-positive-lower-density-of-large-prime/README.md#openai-026) | 1 |
| 027 | [Potential integral density on curve character varieties](number-theory/027-potential-integral-density-on-curve/README.md#openai-027) | 1 |
| 028 | [Uniformly bounded components of Gaussian-prime graphs](number-theory/028-uniformly-bounded-components/README.md#openai-028) | 1 |
| 029 | [Primitive roots for every admissible integer base](number-theory/029-primitive-roots-for-every-admissible/README.md#openai-029) | 2 |
| 030 | [Modularity of elliptic curves over imaginary quadratic fields](number-theory/030-modularity-of-elliptic-curves-over/README.md#openai-030) | 1 |
| 031 | [Uchida’s conjecture for open homomorphisms of Galois groups](number-theory/031-uchidas-conjecture-for-open/README.md#openai-031) | 1 |
| 032 | [The rational Hodge conjecture for CM abelian varieties](algebraic-and-complex-geometry/032-the-rational-hodge-conjecture-for-cm/README.md#openai-032) | 5 |
| 033 | [Iitaka subadditivity, variation, and logarithmic additivity](algebraic-and-complex-geometry/033-iitaka-subadditivity-variation/README.md#openai-033) | 5 |
| 034 | [Log abundance for compact Kähler spaces under logarithmic Iitaka subadditivity](algebraic-and-complex-geometry/034-log-abundance-for-compact-kahler-spaces/README.md#openai-034) | 14 |
| 035 | [Log-canonical threefold abundance in numerical dimension one](algebraic-and-complex-geometry/035-log-canonical-threefold-abundance/README.md#openai-035) | 2 |
| 036 | [Numerical semiampleness and generalized minimal models](algebraic-and-complex-geometry/036-numerical-semiampleness-and-generalized/README.md#openai-036) | 4 |
| 037 | [The ordinary-double-point volume gap](algebraic-and-complex-geometry/037-the-ordinary-double-point-volume-gap/README.md#openai-037) | 2 |
| 038 | [Fujita’s freeness conjecture](algebraic-and-complex-geometry/038-fujitas-freeness-conjecture/README.md#openai-038) | 1 |
| 039 | [Nagata’s conjecture and maximal Seshadri constants](algebraic-and-complex-geometry/039-nagatas-conjecture-and-maximal-seshadri/README.md#openai-039) | 4 |
| 040 | [Bloch’s conjecture for complex surfaces](algebraic-and-complex-geometry/040-blochs-conjecture-for-complex-surfaces/README.md#openai-040) | 1 |
| 041 | [Hyperkähler SYZ and projective-space bases](algebraic-and-complex-geometry/041-hyperkahler-syz-and-projective-space/README.md#openai-041) | 2 |
| 042 | [Oka classification for minimal compact complex surfaces: Kodaira dimension zero and class VII](algebraic-and-complex-geometry/042-oka-classification-for-minimal-compact/README.md#openai-042) | 1 |
| 043 | [P = W for fixed-determinant SLn moduli spaces](algebraic-and-complex-geometry/043-p-w-for-fixed-determinant-sln-moduli/README.md#openai-043) | 1 |
| 044 | [The equivariant cohomological Hikita conjecture](algebraic-and-complex-geometry/044-the-equivariant-cohomological-hikita/README.md#openai-044) | 1 |
| 046 | [Shafarevich counterexamples in dimension two and with large fundamental group](algebraic-and-complex-geometry/046-shafarevich-counterexamples/README.md#openai-046) | 2 |
| 047 | [Zariski cancellation and affine fibrations over the complex numbers](algebraic-and-complex-geometry/047-zariski-cancellation-and-affine/README.md#openai-047) | 1 |
| 048 | [A characteristic-zero counterexample to Lipman–Zariski](algebraic-and-complex-geometry/048-a-characteristic-zero-counterexample/README.md#openai-048) | 1 |
| 049 | [A stable-coordinate counterexample in four variables](algebraic-and-complex-geometry/049-a-stable-coordinate-counterexample/README.md#openai-049) | 2 |
| 050 | [A counterexample to Griffiths’ positivity conjecture](algebraic-and-complex-geometry/050-a-counterexample-to-griffiths/README.md#openai-050) | 1 |
| 051 | [Kobayashi’s canonical-ampleness conjecture](algebraic-and-complex-geometry/051-kobayashis-canonical-ampleness/README.md#openai-051) | 1 |
| 052 | [Tangent splittings and product decompositions](algebraic-and-complex-geometry/052-tangent-splittings-and-product/README.md#openai-052) | 2 |
| 053 | [A counterexample to Pixton completeness in Chow](algebraic-and-complex-geometry/053-a-counterexample-to-pixton-completeness/README.md#openai-053) | 1 |
| 054 | [Irrational cubic fourfolds with Hodge-theoretic and categorical K3 associations](algebraic-and-complex-geometry/054-irrational-cubic-fourfolds-with-hodge/README.md#openai-054) | 1 |
| 055 | [Gepner symmetry and large-volume stability on threefolds](algebraic-and-complex-geometry/055-gepner-symmetry-and-large-volume/README.md#openai-055) | 2 |
| 056 | [Termination of projective and Kähler fourfold minimal model programs](algebraic-and-complex-geometry/056-termination-of-projective-and-kahler/README.md#openai-056) | 5 |
| 057 | [Fundamental groups of special complex varieties and root orbifolds](algebraic-and-complex-geometry/057-fundamental-groups-of-special-complex/README.md#openai-057) | 3 |
| 058 | [Semialgebraic universal covers and bounded domains](algebraic-and-complex-geometry/058-semialgebraic-universal-covers/README.md#openai-058) | 2 |
| 059 | [Counterexamples to Zariski’s multiplicity conjecture](algebraic-and-complex-geometry/059-counterexamples-to-zariskis/README.md#openai-059) | 2 |
| 060 | [The Global Spherical Shell conjecture](algebraic-and-complex-geometry/060-the-global-spherical-shell-conjecture/README.md#openai-060) | 1 |
| 062 | [Projective contact classification and the LeBrun–Salamon conjecture](algebraic-and-complex-geometry/062-projective-contact-classification/README.md#openai-062) | 1 |
| 063 | [The generalized Mukai conjecture](algebraic-and-complex-geometry/063-the-generalized-mukai-conjecture/README.md#openai-063) | 1 |
| 064 | [Topological triviality of μ-constant surface singularities](algebraic-and-complex-geometry/064-topological-triviality-of-constant/README.md#openai-064) | 1 |
| 065 | [Virasoro constraints for complete intersections and projective-bundle towers](algebraic-and-complex-geometry/065-virasoro-constraints-for-complete/README.md#openai-065) | 2 |
| 066 | [Bounded klt complements for Fano contractions](algebraic-and-complex-geometry/066-bounded-klt-complements-for-fano/README.md#openai-066) | 2 |
| 067 | [The Campana–Peternell conjecture in dimension six](algebraic-and-complex-geometry/067-the-campana-peternell-conjecture/README.md#openai-067) | 1 |
| 068 | [Anticanonical nonvanishing in every dimension](algebraic-and-complex-geometry/068-anticanonical-nonvanishing-in-every/README.md#openai-068) | 7 |
| 069 | [Global quantum geometric Langlands at irrational level](algebraic-and-complex-geometry/069-global-quantum-geometric-langlands/README.md#openai-069) | 1 |
| 071 | [Koebe’s circle-domain conjecture](real-and-complex-analysis/071-koebes-circle-domain-conjecture/README.md#openai-071) | 2 |
| 072 | [Brennan's conjecture and the integral-means spectrum](real-and-complex-analysis/072-brennans-conjecture-and-the-integral/README.md#openai-072) | 2 |
| 073 | [The Falconer distance conjecture](real-and-complex-analysis/073-the-falconer-distance-conjecture/README.md#openai-073) | 1 |
| 074 | [Kakeya in three and four dimensions](real-and-complex-analysis/074-kakeya-in-three-and-four-dimensions/README.md#openai-074) | 2 |
| 075 | [The $L\log L$ Fourier-convergence conjecture](real-and-complex-analysis/075-the-fourier-convergence-conjecture/README.md#openai-075) | 1 |
| 076 | [Real ultraflat Littlewood polynomials and unbounded binary merit factors](real-and-complex-analysis/076-real-ultraflat-littlewood-polynomials/README.md#openai-076) | 3 |
| 077 | [Fourier restriction for positively curved surfaces](real-and-complex-analysis/077-fourier-restriction-for-positively/README.md#openai-077) | 2 |
| 078 | [The three-dimensional Bochner–Riesz conjecture](real-and-complex-analysis/078-the-three-dimensional-bochner-riesz/README.md#openai-078) | 1 |
| 079 | [Local smoothing for the Euclidean wave equation](real-and-complex-analysis/079-local-smoothing-for-the-euclidean-wave/README.md#openai-079) | 2 |
| 080 | [The exact Sobolev endpoint for Schrödinger convergence](real-and-complex-analysis/080-the-exact-sobolev-endpoint/README.md#openai-080) | 2 |
| 081 | [Riesz transforms and rectifiability in higher codimension](real-and-complex-analysis/081-riesz-transforms-and-rectifiability/README.md#openai-081) | 1 |
| 082 | [Annular variation and dyadic absolute bounds for the triangular Hilbert transform](real-and-complex-analysis/082-annular-variation-and-dyadic-absolute/README.md#openai-082) | 3 |
| 083 | [Hilbert transforms along Lipschitz directions](real-and-complex-analysis/083-hilbert-transforms-along-lipschitz/README.md#openai-083) | 1 |
| 084 | [The geometric case of the Erdős similarity conjecture](real-and-complex-analysis/084-the-geometric-case-of-the-erdos/README.md#openai-084) | 2 |
| 085 | [Endpoint Sobolev regularity of centered disk averages](real-and-complex-analysis/085-endpoint-sobolev-regularity-of-centered/README.md#openai-085) | 1 |
| 086 | [An L3 bound for the trilinear Hilbert transform](real-and-complex-analysis/086-an-l3-bound-for-the-trilinear-hilbert/README.md#openai-086) | 1 |
| 087 | [The Mahler conjectures, functional inequalities and polar-product symplectic width](convex-and-metric-geometry/087-the-mahler-conjectures-functional/README.md#openai-087) | 3 |
| 088 | [Sharp projection-body inequalities and a counterexample to simplex maximization](convex-and-metric-geometry/088-sharp-projection-body-inequalities/README.md#openai-088) | 2 |
| 089 | [Bounded-distortion L1 embeddings of planar and bounded-treewidth graphs](convex-and-metric-geometry/089-bounded-distortion-l1-embeddings/README.md#openai-089) | 2 |
| 090 | [Triangular-lattice optimality, long-range Riesz and Coulomb energies, and spherical logarithmic energy](convex-and-metric-geometry/090-triangular-lattice-optimality-long/README.md#openai-090) | 4 |
| 091 | [Logarithmic and Lp Brunn–Minkowski inequalities and the B-conjecture](convex-and-metric-geometry/091-logarithmic-and-lp-brunn-minkowski/README.md#openai-091) | 1 |
| 092 | [The optimal order of convex-body covering density](convex-and-metric-geometry/092-the-optimal-order-of-convex-body/README.md#openai-092) | 2 |
| 093 | [Dimension-free logarithmic Sobolev inequality for subgaussian log-concave measures](convex-and-metric-geometry/093-dimension-free-logarithmic-sobolev/README.md#openai-093) | 1 |
| 094 | [Subpolynomial dimension reduction in Lp](convex-and-metric-geometry/094-subpolynomial-dimension-reduction-in-lp/README.md#openai-094) | 1 |
| 095 | [Hyperbolicity cones without semidefinite lifts](convex-and-metric-geometry/095-hyperbolicity-cones-without/README.md#openai-095) | 3 |
| 096 | [The Gaussian propeller conjecture in every dimension](convex-and-metric-geometry/096-the-gaussian-propeller-conjecture/README.md#openai-096) | 1 |
| 097 | [The Euclidean Steinitz–Bergström bound](convex-and-metric-geometry/097-the-euclidean-steinitz-bergstrom-bound/README.md#openai-097) | 1 |
| 098 | [Compact counterexamples to bi-Lipschitz dimension reduction](convex-and-metric-geometry/098-compact-counterexamples-to-bi-lipschitz/README.md#openai-098) | 1 |
| 099 | [The sharp exponential scale of edit-distance distortion](convex-and-metric-geometry/099-the-sharp-exponential-scale-of-edit/README.md#openai-099) | 3 |
| 100 | [Cylinder coverings below the half-area bound](convex-and-metric-geometry/100-cylinder-coverings-below-the-half-area/README.md#openai-100) | 4 |
| 101 | [The sharp simplex conjecture for isotropic constants](convex-and-metric-geometry/101-the-sharp-simplex-conjecture/README.md#openai-101) | 1 |
| 102 | [The Unique Games Conjecture and optimal approximation thresholds](theoretical-computer-science/102-the-unique-games-conjecture-and-optimal/README.md#openai-102) | 5 |
| 103 | [Exact derandomization of logarithmic space: $\mathsf L=\mathsf{RL}=\mathsf{BPL}$](theoretical-computer-science/103-exact-derandomization-of-logarithmic/README.md#openai-103) | 1 |
| 104 | [Quasipolynomial algorithms for mean-payoff, stochastic and parity games](theoretical-computer-science/104-quasipolynomial-algorithms-for-mean/README.md#openai-104) | 4 |
| 105 | [Perfect completeness for 2-to-1 games](theoretical-computer-science/105-perfect-completeness-for-2-to-1-games/README.md#openai-105) | 1 |
| 106 | [Hardness of coloring three-colorable graphs](theoretical-computer-science/106-hardness-of-coloring-three-colorable/README.md#openai-106) | 1 |
| 107 | [Matrix multiplication with exponent at most 9/4](theoretical-computer-science/107-matrix-multiplication-with-exponent/README.md#openai-107) | 3 |
| 108 | [A cubic permanent–determinant lower bound](theoretical-computer-science/108-a-cubic-permanent-determinant-lower/README.md#openai-108) | 1 |
| 109 | [Integer multiplication below $n\log n$](theoretical-computer-science/109-integer-multiplication-below/README.md#openai-109) | 1 |
| 110 | [Optimal-order randomized k-server on arbitrary metrics](theoretical-computer-science/110-optimal-order-randomized-k-server/README.md#openai-110) | 2 |
| 111 | [One-sample matroid prophet inequalities against an almighty adversary](theoretical-computer-science/111-one-sample-matroid-prophet-inequalities/README.md#openai-111) | 1 |
| 112 | [Beyond the square-root exponent for depth-three circuits](theoretical-computer-science/112-beyond-the-square-root-exponent/README.md#openai-112) | 1 |
| 113 | [Approximate counting and entropy of perfect matchings](theoretical-computer-science/113-approximate-counting-and-entropy/README.md#openai-113) | 2 |
| 114 | [Approximate counting of common integer polymatroid bases](theoretical-computer-science/114-approximate-counting-of-common-integer/README.md#openai-114) | 2 |
| 115 | [Sampling and counting contingency tables with arbitrary margins](theoretical-computer-science/115-sampling-and-counting-contingency/README.md#openai-115) | 2 |
| 116 | [Uniform black-box noncommutative identity testing across characteristics](theoretical-computer-science/116-uniform-black-box-noncommutative/README.md#openai-116) | 3 |
| 117 | [Uniform sparsest cut: hardness and semidefinite gaps](theoretical-computer-science/117-uniform-sparsest-cut-hardness/README.md#openai-117) | 2 |
| 118 | [Bin packing and unbounded configuration-LP gaps](theoretical-computer-science/118-bin-packing-and-unbounded-configuration/README.md#openai-118) | 1 |
| 119 | [The Courtade–Kumar and Hellinger conjectures](theoretical-computer-science/119-the-courtade-kumar-and-hellinger/README.md#openai-119) | 2 |
| 120 | [Almost-linear-time exact matching and prescribed-degree factors in general graphs](theoretical-computer-science/120-almost-linear-time-exact-matching/README.md#openai-120) | 1 |
| 121 | [Almost-linear approximation of edit distance](theoretical-computer-science/121-almost-linear-approximation-of-edit/README.md#openai-121) | 1 |
| 122 | [Quantitative trace-reconstruction bounds with a uniform decoder](theoretical-computer-science/122-quantitative-trace-reconstruction/README.md#openai-122) | 3 |
| 124 | [Polynomial-time scheduling on three identical machines](theoretical-computer-science/124-polynomial-time-scheduling-on-three/README.md#openai-124) | 1 |
| 125 | [The metric k-median approximation threshold and recovery](theoretical-computer-science/125-the-metric-k-median-approximation/README.md#openai-125) | 2 |
| 126 | [Exponential semidefinite complexity of perfect matching](theoretical-computer-science/126-exponential-semidefinite-complexity/README.md#openai-126) | 1 |
| 127 | [Average sensitivity of polynomial threshold functions](theoretical-computer-science/127-average-sensitivity-of-polynomial/README.md#openai-127) | 1 |
| 128 | [A factor-two approximation for shortest common superstring](theoretical-computer-science/128-a-factor-two-approximation-for-shortest/README.md#openai-128) | 1 |
| 129 | [Exponential state costs for two-way automata](theoretical-computer-science/129-exponential-state-costs-for-two-way/README.md#openai-129) | 2 |
| 130 | [Exact Fourier transforms below $n\log n$](theoretical-computer-science/130-exact-fourier-transforms-below/README.md#openai-130) | 2 |
| 131 | [Rapid mixing of graph switches for every degree sequence](theoretical-computer-science/131-rapid-mixing-of-graph-switches/README.md#openai-131) | 1 |
| 132 | [A superquadratic separation of sensitivity and block sensitivity](theoretical-computer-science/132-a-superquadratic-separation/README.md#openai-132) | 1 |
| 133 | [The computational complexity of Weisfeiler–Leman refinement](theoretical-computer-science/133-the-computational-complexity/README.md#openai-133) | 4 |
| 134 | [Generalized star height at most three](theoretical-computer-science/134-generalized-star-height-at-most-three/README.md#openai-134) | 3 |
| 135 | [Homogeneous depth-five lower bounds for iterated matrix multiplication](theoretical-computer-science/135-homogeneous-depth-five-lower-bounds/README.md#openai-135) | 1 |
| 136 | [A quasilinear PCP theorem for PPAD](theoretical-computer-science/136-a-quasilinear-pcp-theorem-for-ppad/README.md#openai-136) | 1 |
| 137 | [One-tape time simulation in two-fifths-power space](theoretical-computer-science/137-one-tape-time-simulation-in-two-fifths/README.md#openai-137) | 1 |
| 138 | [Subset Sum in $O(2^{0.49n})$ time](theoretical-computer-science/138-subset-sum-in-time/README.md#openai-138) | 2 |
| 139 | [Subpolynomial query complexity for log-concave sampling](theoretical-computer-science/139-subpolynomial-query-complexity-for-log/README.md#openai-139) | 1 |
| 140 | [Memory–sample lower bounds for noiseless Gaussian regression](theoretical-computer-science/140-memory-sample-lower-bounds/README.md#openai-140) | 6 |
| 141 | [Existential–universal real sentences in the counting hierarchy](theoretical-computer-science/141-existential-universal-real-sentences/README.md#openai-141) | 1 |
| 142 | [Deterministic polynomial factorization over prime fields](theoretical-computer-science/142-deterministic-polynomial-factorization/README.md#openai-142) | 1 |
| 143 | [Hilbert's sixteenth problem: uniform bounds for limit cycles](dynamical-systems-and-ergodic-theory/143-hilberts-sixteenth-problem-uniform/README.md#openai-143) | 2 |
| 144 | [Banach’s simple Lebesgue-spectrum problem](dynamical-systems-and-ergodic-theory/144-banachs-simple-lebesgue-spectrum-problem/README.md#openai-144) | 1 |
| 145 | [Rokhlin’s multiple-mixing problem](dynamical-systems-and-ergodic-theory/145-rokhlins-multiple-mixing-problem/README.md#openai-145) | 1 |
| 146 | [Positive metric entropy for the standard map](dynamical-systems-and-ergodic-theory/146-positive-metric-entropy/README.md#openai-146) | 1 |
| 147 | [The near-boundary Birkhoff conjecture](dynamical-systems-and-ergodic-theory/147-the-near-boundary-birkhoff-conjecture/README.md#openai-147) | 2 |
| 148 | [The entropy-rate dimension formula for self-similar measures](dynamical-systems-and-ergodic-theory/148-the-entropy-rate-dimension-formula/README.md#openai-148) | 1 |
| 149 | [Classwise permanence for weakly reversible mass-action systems](dynamical-systems-and-ergodic-theory/149-classwise-permanence-for-weakly/README.md#openai-149) | 2 |
| 150 | [Weak mixing of triangular billiards with an irrational angle](dynamical-systems-and-ergodic-theory/150-weak-mixing-of-triangular-billiards/README.md#openai-150) | 2 |
| 151 | [A C1 counterexample to the entropy conjecture](dynamical-systems-and-ergodic-theory/151-a-c1-counterexample-to-the-entropy/README.md#openai-151) | 1 |
| 152 | [Zero entropy does not guarantee a smooth positive-volume model](dynamical-systems-and-ergodic-theory/152-zero-entropy-does-not-guarantee/README.md#openai-152) | 1 |
| 153 | [Arithmetic classification and non-Pisot singularity for Bernoulli convolutions](dynamical-systems-and-ergodic-theory/153-arithmetic-classification-and-non-pisot/README.md#openai-153) | 1 |
| 154 | [Pointwise multiple ergodic averages for mixing transformations](dynamical-systems-and-ergodic-theory/154-pointwise-multiple-ergodic-averages/README.md#openai-154) | 4 |
| 155 | [A counterexample to periodic tiling in dimension three](combinatorics/155-a-counterexample-to-periodic-tiling/README.md#openai-155) | 1 |
| 156 | [Borsuk's conjecture fails in dimension nine](combinatorics/156-borsuks-conjecture-fails-in-dimension/README.md#openai-156) | 1 |
| 157 | [Graph coloring, clique minors, and Colin de Verdière invariants](combinatorics/157-graph-coloring-clique-minors-and-colin/README.md#openai-157) | 3 |
| 158 | [The Euclidean plane cannot be colored with five colors](combinatorics/158-the-euclidean-plane-cannot-be-colored/README.md#openai-158) | 1 |
| 159 | [Erdős’s reciprocal-sum conjecture and quasipolynomial Szemerédi bounds](combinatorics/159-erdoss-reciprocal-sum-conjecture/README.md#openai-159) | 1 |
| 160 | [Superexponential van der Waerden numbers](combinatorics/160-superexponential-van-der-waerden-numbers/README.md#openai-160) | 1 |
| 161 | [Counterexamples to Sidorenko’s conjecture and the forcing conjecture](combinatorics/161-counterexamples-to-sidorenkos/README.md#openai-161) | 1 |
| 162 | [Counterexamples to Ryser’s covering conjecture](combinatorics/162-counterexamples-to-rysers-covering/README.md#openai-162) | 2 |
| 164 | [Hindman’s finite sums and products conjecture](combinatorics/164-hindmans-finite-sums-and-products/README.md#openai-164) | 1 |
| 165 | [The Harary–Hill and Zarankiewicz crossing-number formulas](combinatorics/165-the-harary-hill-and-zarankiewicz/README.md#openai-165) | 2 |
| 166 | [The higher-dimensional Erdős distinct-distances conjecture](combinatorics/166-the-higher-dimensional-erdos-distinct/README.md#openai-166) | 1 |
| 167 | [Planar distinct distances and unit-distance bounds](combinatorics/167-planar-distinct-distances-and-unit/README.md#openai-167) | 2 |
| 168 | [Combinatorial invariance of Kazhdan–Lusztig polynomials](combinatorics/168-combinatorial-invariance-of-kazhdan/README.md#openai-168) | 1 |
| 169 | [Shareshian–Wachs elementary positivity](combinatorics/169-shareshian-wachs-elementary-positivity/README.md#openai-169) | 1 |
| 170 | [Sharp logarithmic exponents for off-diagonal Ramsey numbers](combinatorics/170-sharp-logarithmic-exponents-for-off/README.md#openai-170) | 2 |
| 171 | [The hypercube Ramsey conjecture](combinatorics/171-the-hypercube-ramsey-conjecture/README.md#openai-171) | 1 |
| 172 | [Classification of finite Euclidean Ramsey configurations](combinatorics/172-classification-of-finite-euclidean/README.md#openai-172) | 1 |
| 173 | [Seymour’s second-neighborhood conjecture](combinatorics/173-seymours-second-neighborhood-conjecture/README.md#openai-173) | 1 |
| 174 | [Deterministic construction of strong thin spanning trees](combinatorics/174-deterministic-construction-of-strong/README.md#openai-174) | 2 |
| 175 | [Talagrand’s expectation thresholds, discrete convexity, and graph decompositions](combinatorics/175-talagrands-expectation-thresholds/README.md#openai-175) | 3 |
| 176 | [The second Kahn–Kalai conjecture with an edge-count bound](combinatorics/176-the-second-kahn-kalai-conjecture/README.md#openai-176) | 1 |
| 177 | [Bounded-degree coboundary expanders](combinatorics/177-bounded-degree-coboundary-expanders/README.md#openai-177) | 1 |
| 178 | [Deterministic nonbipartite Ramanujan graphs in every fixed degree](combinatorics/178-deterministic-nonbipartite-ramanujan/README.md#openai-178) | 1 |
| 179 | [The circulant Hadamard and Barker-sequence conjectures](combinatorics/179-the-circulant-hadamard-and-barker/README.md#openai-179) | 1 |
| 180 | [Barnette’s Hamiltonian-cycle conjecture](combinatorics/180-barnettes-hamiltonian-cycle-conjecture/README.md#openai-180) | 1 |
| 181 | [The Erdős–Gallai cycle-decomposition conjecture](combinatorics/181-the-erdos-gallai-cycle-decomposition/README.md#openai-181) | 1 |
| 182 | [Power savings for intersective polynomial differences and prime arguments](combinatorics/182-power-savings-for-intersective/README.md#openai-182) | 3 |
| 183 | [Power savings for planar halving lines and k-sets](combinatorics/183-power-savings-for-planar-halving-lines/README.md#openai-183) | 1 |
| 184 | [Correspondence coloring with a fixed forbidden subgraph](combinatorics/184-correspondence-coloring-with-a-fixed/README.md#openai-184) | 2 |
| 185 | [Counterexamples to infinite matroid intersection and packing/covering](combinatorics/185-counterexamples-to-infinite-matroid/README.md#openai-185) | 1 |
| 186 | [Uniform influence and sharp thresholds for graph and hypergraph properties](combinatorics/186-uniform-influence-and-sharp-thresholds/README.md#openai-186) | 2 |
| 187 | [Snaky in 21 Maker moves](combinatorics/187-snaky-in-21-maker-moves/README.md#openai-187) | 1 |
| 188 | [The sharp terminal leave in random triangle removal](combinatorics/188-the-sharp-terminal-leave-in-random/README.md#openai-188) | 1 |
| 189 | [Cycle–clique Ramsey numbers](combinatorics/189-cycle-clique-ramsey-numbers/README.md#openai-189) | 1 |
| 190 | [Polynomial removal fails for ordered binary matrices](combinatorics/190-polynomial-removal-fails-for-ordered/README.md#openai-190) | 1 |
| 191 | [A power improvement in the Heilbronn triangle lower bound](combinatorics/191-a-power-improvement-in-the-heilbronn/README.md#openai-191) | 1 |
| 192 | [Boolean functions violate the square-root degree bound by arbitrary factors](combinatorics/192-boolean-functions-violate-the-square/README.md#openai-192) | 1 |
| 193 | [Serre’s intersection-multiplicity conjecture](algebra/193-serres-intersection-multiplicity/README.md#openai-193) | 1 |
| 194 | [Lech’s multiplicity conjecture](algebra/194-lechs-multiplicity-conjecture/README.md#openai-194) | 1 |
| 195 | [A counterexample to the small Cohen–Macaulay module conjecture](algebra/195-a-counterexample-to-the-small-cohen/README.md#openai-195) | 1 |
| 196 | [A counterexample to Kaplansky’s zero-divisor conjecture](algebra/196-a-counterexample-to-kaplanskys-zero/README.md#openai-196) | 1 |
| 197 | [A torsion-free group algebra that is not directly finite](algebra/197-a-torsion-free-group-algebra-that-is/README.md#openai-197) | 4 |
| 198 | [A counterexample to finitistic-dimension finiteness](algebra/198-a-counterexample-to-finitistic/README.md#openai-198) | 1 |
| 199 | [Counterexamples to Auslander–Reiten, Tachikawa and related homological conjectures](algebra/199-counterexamples-to-auslander-reiten/README.md#openai-199) | 2 |
| 200 | [Eisenbud–Green–Harris and lex-plus-powers](algebra/200-eisenbud-green-harris-and-lex-plus/README.md#openai-200) | 2 |
| 201 | [A counterexample to Kurosh’s division-ring problem](algebra/201-a-counterexample-to-kuroshs-division/README.md#openai-201) | 1 |
| 202 | [The blockwise Alperin weight conjecture](algebra/202-the-blockwise-alperin-weight-conjecture/README.md#openai-202) | 1 |
| 203 | [Donovan's conjecture over fields and complete mixed-characteristic DVRs](algebra/203-donovans-conjecture-over-fields/README.md#openai-203) | 2 |
| 204 | [Tensor saturation for even spin groups](algebra/204-tensor-saturation-for-even-spin-groups/README.md#openai-204) | 1 |
| 205 | [Saxl’s conjecture and universal tensor squares](algebra/205-saxls-conjecture-and-universal-tensor/README.md#openai-205) | 2 |
| 206 | [Finite lattice representation and undecidability](algebra/206-finite-lattice-representation/README.md#openai-206) | 2 |
| 207 | [The ℓ¹-Bass conjecture for all discrete groups](algebra/207-the-l1-bass-conjecture-for-all-discrete/README.md#openai-207) | 2 |
| 208 | [Finite symmetric tensor categories and the Verlinde tower](algebra/208-finite-symmetric-tensor-categories/README.md#openai-208) | 1 |
| 209 | [Integral counterexamples to Gersten’s conjecture](algebra/209-integral-counterexamples-to-gerstens/README.md#openai-209) | 2 |
| 210 | [Foulkes' conjecture for sixth powers and quadratic stabilization](algebra/210-foulkes-conjecture-for-sixth-powers/README.md#openai-210) | 2 |
| 211 | [The geometric phase diagram, diffusion, and spectra of random planar maps](probability-and-statistical-mechanics/211-the-geometric-phase-diagram-diffusion/README.md#openai-211) | 7 |
| 212 | [Planar first-passage geometry and the absence of bigeodesics](probability-and-statistical-mechanics/212-planar-first-passage-geometry/README.md#openai-212) | 2 |
| 213 | [Critical percolation on every quasi-transitive graph](probability-and-statistical-mechanics/213-critical-percolation-on-every-quasi/README.md#openai-213) | 2 |
| 214 | [The Benjamini–Schramm nonuniqueness conjecture](probability-and-statistical-mechanics/214-the-benjamini-schramm-nonuniqueness/README.md#openai-214) | 1 |
| 215 | [Canonical $O(3)$ continuum limit and exact $O(4)$ mass asymptotics](probability-and-statistical-mechanics/215-canonical-continuum-limit-and-exact/README.md#openai-215) | 5 |
| 216 | [Critical and near-critical XY scaling and BKT universality](probability-and-statistical-mechanics/216-critical-and-near-critical-xy-scaling/README.md#openai-216) | 6 |
| 217 | [The low-temperature Sherrington–Kirkpatrick fluctuation law](probability-and-statistical-mechanics/217-the-low-temperature-sherrington/README.md#openai-217) | 2 |
| 218 | [Conformal universality for weakly interacting and random-bond Ising models](probability-and-statistical-mechanics/218-conformal-universality-for-weakly/README.md#openai-218) | 6 |
| 219 | [GOE bulk universality for regular graphs with weak Anderson disorder](probability-and-statistical-mechanics/219-goe-bulk-universality-for-regular/README.md#openai-219) | 2 |
| 220 | [Directional zero–one laws beyond iid environments and iid ballisticity](probability-and-statistical-mechanics/220-directional-zero-one-laws-beyond-iid/README.md#openai-220) | 3 |
| 221 | [The Mézard–Parisi formula for diluted spin glasses](probability-and-statistical-mechanics/221-the-mezard-parisi-formula-for-diluted/README.md#openai-221) | 1 |
| 222 | [Perceptron free energies and microscopic jamming exponents](probability-and-statistical-mechanics/222-perceptron-free-energies/README.md#openai-222) | 4 |
| 223 | [Random-cluster interfaces: critical, disordered, thermal, and natural-time scaling](probability-and-statistical-mechanics/223-random-cluster-interfaces-critical/README.md#openai-223) | 6 |
| 224 | [Critical and quenched near-critical universality for Poisson–Voronoi percolation](probability-and-statistical-mechanics/224-critical-and-quenched-near-critical/README.md#openai-224) | 3 |
| 225 | [Gaussian free field limits throughout the balanced six-vertex regime](probability-and-statistical-mechanics/225-gaussian-free-field-limits-throughout/README.md#openai-225) | 1 |
| 226 | [The double-dimer loop ensemble converges to CLE4](probability-and-statistical-mechanics/226-the-double-dimer-loop-ensemble/README.md#openai-226) | 1 |
| 227 | [Critical SK autocorrelation processes and dynamics across the temperature transition](probability-and-statistical-mechanics/227-critical-sk-autocorrelation-processes/README.md#openai-227) | 8 |
| 228 | [Continuum phase transitions for radial pair potentials](probability-and-statistical-mechanics/228-continuum-phase-transitions-for-radial/README.md#openai-228) | 2 |
| 229 | [Exact three- and four-state reconstruction thresholds and four-state tree capacity](probability-and-statistical-mechanics/229-exact-three-and-four-state/README.md#openai-229) | 3 |
| 230 | [Exact Hausdorff gauges for SLE](probability-and-statistical-mechanics/230-exact-hausdorff-gauges-for-sle/README.md#openai-230) | 2 |
| 231 | [The free uniform spanning forest is a factor of IID](probability-and-statistical-mechanics/231-the-free-uniform-spanning-forest-is/README.md#openai-231) | 1 |
| 232 | [Gaussian fields and interfaces for triangular-lattice Lipschitz heights](probability-and-statistical-mechanics/232-gaussian-fields-and-interfaces/README.md#openai-232) | 3 |
| 233 | [The joint critical Ashkin–Teller current limit](probability-and-statistical-mechanics/233-the-joint-critical-ashkin-teller/README.md#openai-233) | 1 |
| 234 | [All-temperature pressure of orthogonally invariant Ising spin glasses](probability-and-statistical-mechanics/234-all-temperature-pressure/README.md#openai-234) | 1 |
| 235 | [Limiting random SAT thresholds, sharp variance and computability](probability-and-statistical-mechanics/235-limiting-random-sat-thresholds-sharp/README.md#openai-235) | 4 |
| 236 | [The exact factor-of-IID threshold for free Ising spins on trees](probability-and-statistical-mechanics/236-the-exact-factor-of-iid-threshold/README.md#openai-236) | 1 |
| 237 | [The three-quarter exponent for honeycomb self-avoiding walk](probability-and-statistical-mechanics/237-the-three-quarter-exponent/README.md#openai-237) | 13 |
| 238 | [Optimal logarithmic mixing of the Thorp shuffle](probability-and-statistical-mechanics/238-optimal-logarithmic-mixing-of-the-thorp/README.md#openai-238) | 12 |
| 239 | [Sharp singularity rates for symmetric random sign matrices](probability-and-statistical-mechanics/239-sharp-singularity-rates-for-symmetric/README.md#openai-239) | 2 |
| 240 | [Shelah's eventual categoricity and the prescribed-threshold obstruction](mathematical-logic/240-shelahs-eventual-categoricity/README.md#openai-240) | 2 |
| 241 | [Rigidity of the Turing degrees](mathematical-logic/241-rigidity-of-the-turing-degrees/README.md#openai-241) | 1 |
| 242 | [Single-fold Diophantine representations and undecidability under an at-most-one-solution promise](mathematical-logic/242-single-fold-diophantine-representations/README.md#openai-242) | 1 |
| 243 | [Separating choiceless counting from polynomial time and witnessed choice](mathematical-logic/243-separating-choiceless-counting/README.md#openai-243) | 2 |
| 244 | [The Partition Principle does not imply Choice](mathematical-logic/244-the-partition-principle-does-not-imply/README.md#openai-244) | 1 |
| 245 | [Weak normalization implies strong normalization in pure type systems](mathematical-logic/245-weak-normalization-implies-strong/README.md#openai-245) | 1 |
| 246 | [Cannon's conjecture](group-theory/246-cannons-conjecture/README.md#openai-246) | 1 |
| 247 | [An infinite finitely presented residually finite 2-group and a finitely presented nil algebra](group-theory/247-an-infinite-finitely-presented/README.md#openai-247) | 2 |
| 248 | [Thompson's group F is nonamenable](group-theory/248-thompsons-group-f-is-nonamenable/README.md#openai-248) | 1 |
| 249 | [A finitely generated Eilenberg–Ganea counterexample](group-theory/249-a-finitely-generated-eilenberg-ganea/README.md#openai-249) | 1 |
| 250 | [Boone–Higman embeddings with higher finiteness](group-theory/250-boone-higman-embeddings-with-higher/README.md#openai-250) | 3 |
| 251 | [Amenability, unitarizability, and strong Ulam stability](group-theory/251-amenability-unitarizability-and-strong/README.md#openai-251) | 2 |
| 252 | [A torsion-free hyperbolic group that is neither residually finite nor linear over any field](group-theory/252-a-torsion-free-hyperbolic-group-that-is/README.md#openai-252) | 1 |
| 253 | [An infinite finitely presented simple amenable group](group-theory/253-an-infinite-finitely-presented-simple/README.md#openai-253) | 1 |
| 254 | [Classifying spaces and geometric obstructions for Artin groups](group-theory/254-classifying-spaces-and-geometric/README.md#openai-254) | 3 |
| 255 | [Quasi-isometric recognition of virtually polycyclic groups](group-theory/255-quasi-isometric-recognition/README.md#openai-255) | 1 |
| 256 | [Nonsingular systems of equations over arbitrary groups](group-theory/256-nonsingular-systems-of-equations-over/README.md#openai-256) | 2 |
| 257 | [A hyperbolic group without a geometric CAT(0) action](group-theory/257-a-hyperbolic-group-without-a-geometric/README.md#openai-257) | 1 |
| 258 | [Gersten’s conjecture and virtual compact specialness of one-relator groups](group-theory/258-gerstens-conjecture-and-virtual-compact/README.md#openai-258) | 2 |
| 259 | [A group without fixed price](group-theory/259-a-group-without-fixed-price/README.md#openai-259) | 1 |
| 260 | [Spacetime Penrose inequalities: enclosing area, charge, rotation, and anti-de Sitter extensions](mathematical-physics/260-spacetime-penrose-inequalities/README.md#openai-260) | 13 |
| 261 | [Localization and delocalization in the Anderson model](mathematical-physics/261-localization-and-delocalization/README.md#openai-261) | 2 |
| 262 | [Sharp finite-matrix Lieb–Thirring inequalities and all equality cases](mathematical-physics/262-sharp-finite-matrix-lieb-thirring/README.md#openai-262) | 3 |
| 263 | [The ionization and generalized ionization conjectures](mathematical-physics/263-the-ionization-and-generalized/README.md#openai-263) | 3 |
| 264 | [Strong cosmic censorship near two-ended Kerr data](mathematical-physics/264-strong-cosmic-censorship-near-two-ended/README.md#openai-264) | 3 |
| 265 | [Area laws and tensor networks for two-dimensional gapped systems](mathematical-physics/265-area-laws-and-tensor-networks-for-two/README.md#openai-265) | 2 |
| 266 | [Exactly three mutually unbiased bases in dimension six](mathematical-physics/266-exactly-three-mutually-unbiased-bases/README.md#openai-266) | 2 |
| 267 | [Positive-temperature Bose–Einstein condensation and exact quantum depletion](mathematical-physics/267-positive-temperature-bose-einstein/README.md#openai-267) | 5 |
| 268 | [The spin-one Haldane gap](mathematical-physics/268-the-spin-one-haldane-gap/README.md#openai-268) | 2 |
| 269 | [Uniform Laughlin gap and stability under bounded scalar disorder](mathematical-physics/269-uniform-laughlin-gap-and-stability/README.md#openai-269) | 2 |
| 270 | [Threshold and positive-energy bound states of the BFSS matrix model](mathematical-physics/270-threshold-and-positive-energy-bound/README.md#openai-270) | 2 |
| 271 | [Bloch's law, its lattice correction, and the spherical magnetization law](mathematical-physics/271-blochs-law-its-lattice-correction/README.md#openai-271) | 4 |
| 272 | [Entanglement without distillable secret key](mathematical-physics/272-entanglement-without-distillable-secret/README.md#openai-272) | 1 |
| 273 | [The entropy photon-number inequality](mathematical-physics/273-the-entropy-photon-number-inequality/README.md#openai-273) | 1 |
| 274 | [Parity is not in QAC0](mathematical-physics/274-parity-is-not-in-qac0/README.md#openai-274) | 2 |
| 275 | [QMA-hardness of continuum Coulomb energy](mathematical-physics/275-qma-hardness-of-continuum-coulomb-energy/README.md#openai-275) | 2 |
| 276 | [Classical capacity of generalized amplitude damping](mathematical-physics/276-classical-capacity-of-generalized/README.md#openai-276) | 1 |
| 277 | [Threshold repetition for entangled games](mathematical-physics/277-threshold-repetition-for-entangled-games/README.md#openai-277) | 1 |
| 278 | [Failure of Kohn–Sham ensemble representation](mathematical-physics/278-failure-of-kohn-sham-ensemble/README.md#openai-278) | 1 |
| 279 | [Exact quantum factoring over a fixed finite gate set](mathematical-physics/279-exact-quantum-factoring-over-a-fixed/README.md#openai-279) | 1 |
| 280 | [Unitary vertex operator algebras and conformal nets](mathematical-physics/280-unitary-vertex-operator-algebras/README.md#openai-280) | 1 |
| 281 | [QAOA attains the SK optimum in the thermodynamic-first limit](mathematical-physics/281-qaoa-attains-the-sk-optimum/README.md#openai-281) | 2 |
| 282 | [From scale symmetry to local conformal symmetry in four-dimensional QFT](mathematical-physics/282-from-scale-symmetry-to-local-conformal/README.md#openai-282) | 1 |
| 283 | [Polynomial-time unitary synthesis from a Boolean oracle](mathematical-physics/283-polynomial-time-unitary-synthesis/README.md#openai-283) | 1 |
| 284 | [The optimal quartic separation between randomized and quantum queries](mathematical-physics/284-the-optimal-quartic-separation-between/README.md#openai-284) | 1 |
| 285 | [Counterexamples to Baum–Connes and Kadison–Kaplansky](operator-algebras/285-counterexamples-to-baum-connes/README.md#openai-285) | 3 |
| 286 | [Rigidity and arithmetic of lattice von Neumann algebras](operator-algebras/286-rigidity-and-arithmetic-of-lattice-von/README.md#openai-286) | 2 |
| 287 | [Isomorphism of the free group factors](operator-algebras/287-isomorphism-of-the-free-group-factors/README.md#openai-287) | 1 |
| 288 | [Kadison's similarity conjecture](operator-algebras/288-kadisons-similarity-conjecture/README.md#openai-288) | 1 |
| 289 | [Strong Kadison–Kastler stability and its spatial boundaries](operator-algebras/289-strong-kadison-kastler-stability/README.md#openai-289) | 3 |
| 290 | [Relative bicentralizers and modular spectral recovery](operator-algebras/290-relative-bicentralizers-and-modular/README.md#openai-290) | 2 |
| 291 | [Cuntz comparison, nuclear dimension, and equivariant Jiang–Su stability](operator-algebras/291-cuntz-comparison-nuclear-dimension/README.md#openai-291) | 4 |
| 292 | [Kirchberg's $\mathcal O_2$ norm-ultrapower embedding problem](operator-algebras/292-kirchbergs-norm-ultrapower-embedding/README.md#openai-292) | 1 |
| 293 | [Invariant projections, hyperinvariant subspaces, and transitive algebras](operator-algebras/293-invariant-projections-hyperinvariant/README.md#openai-293) | 2 |
| 294 | [Kaplansky's quasitrace conjecture and failure of tensor-product stable finiteness](operator-algebras/294-kaplanskys-quasitrace-conjecture/README.md#openai-294) | 1 |
| 295 | [The Kadison–Ringrose cohomology conjecture](operator-algebras/295-the-kadison-ringrose-cohomology/README.md#openai-295) | 1 |
| 296 | [The generator problem for finite factors](operator-algebras/296-the-generator-problem-for-finite-factors/README.md#openai-296) | 1 |
| 297 | [A ZFC counterexample to Naimark's problem](operator-algebras/297-a-zfc-counterexample-to-naimarks-problem/README.md#openai-297) | 1 |
| 298 | [Two notions of free entropy differ even when both are finite](operator-algebras/298-two-notions-of-free-entropy-differ-even/README.md#openai-298) | 1 |
| 299 | [The Kirchberg–Rørdam character criterion and infinite tensor-power Jiang–Su stability](operator-algebras/299-the-kirchberg-rrdam-character-criterion/README.md#openai-299) | 1 |
| 300 | [Approximation and quadratic strong-operator paving](operator-algebras/300-approximation-and-quadratic-strong/README.md#openai-300) | 2 |
| 301 | [Trace cones and Razak–Jacelon stabilization](operator-algebras/301-trace-cones-and-razak-jacelon/README.md#openai-301) | 1 |
| 302 | [Radius of comparison equals half the mean dimension](operator-algebras/302-radius-of-comparison-equals-half/README.md#openai-302) | 2 |
| 303 | [Weak pure infiniteness and Cuntz-algebra absorption](operator-algebras/303-weak-pure-infiniteness-and-cuntz/README.md#openai-303) | 1 |
| 304 | [The Hilbert–Smith conjecture in every dimension](topology/304-the-hilbert-smith-conjecture-in-every/README.md#openai-304) | 1 |
| 305 | [Four-dimensional disk embedding and Wall's conjecture](topology/305-four-dimensional-disk-embedding/README.md#openai-305) | 3 |
| 306 | [The purely cosmetic surgery conjecture](topology/306-the-purely-cosmetic-surgery-conjecture/README.md#openai-306) | 1 |
| 307 | [Failure of rational injectivity for maximal coarse assembly](topology/307-failure-of-rational-injectivity/README.md#openai-307) | 2 |
| 308 | [Finite Smith–Toda complexes at every height](topology/308-finite-smith-toda-complexes-at-every/README.md#openai-308) | 2 |
| 309 | [The Kervaire invariant problem at the prime three](topology/309-the-kervaire-invariant-problem/README.md#openai-309) | 1 |
| 310 | [Quillen's conjecture in rational homology](topology/310-quillens-conjecture-in-rational-homology/README.md#openai-310) | 1 |
| 311 | [The Hovey–Strickland and Chai conjectures](topology/311-the-hovey-strickland-and-chai/README.md#openai-311) | 1 |
| 312 | [The Grothendieck homotopy hypothesis](topology/312-the-grothendieck-homotopy-hypothesis/README.md#openai-312) | 1 |
| 313 | [Finite generation for the $K(n)$-local sphere](topology/313-finite-generation-for-the-local-sphere/README.md#openai-313) | 1 |
| 314 | [Cyclic length and chromatic fixed-point loss](topology/314-cyclic-length-and-chromatic-fixed-point/README.md#openai-314) | 1 |
| 315 | [The four-dimensional Singer conjecture](topology/315-the-four-dimensional-singer-conjecture/README.md#openai-315) | 1 |
| 316 | [Curtis’s conjecture](topology/316-curtiss-conjecture/README.md#openai-316) | 1 |
| 317 | [Thomason model structures in all strict higher dimensions](topology/317-thomason-model-structures-in-all-strict/README.md#openai-317) | 1 |
| 318 | [Chromatic splitting: filtrations and counterexamples](topology/318-chromatic-splitting-filtrations/README.md#openai-318) | 5 |
| 319 | [Counterexamples to finite generation at chromatic height two](topology/319-counterexamples-to-finite-generation/README.md#openai-319) | 1 |
| 320 | [Nonhomeomorphic closed aspherical four-manifolds](topology/320-nonhomeomorphic-closed-aspherical-four/README.md#openai-320) | 1 |
| 321 | [A counterexample to Wall's finite D(2) problem](topology/321-a-counterexample-to-walls-finite-d-2/README.md#openai-321) | 1 |
| 322 | [Tingley’s sphere-isometry problem](functional-analysis/322-tingleys-sphere-isometry-problem/README.md#openai-322) | 1 |
| 323 | [Independence of the separable quotient problem](functional-analysis/323-independence-of-the-separable-quotient/README.md#openai-323) | 1 |
| 324 | [Lipschitz equivalent Banach spaces need not be linearly isomorphic](functional-analysis/324-lipschitz-equivalent-banach-spaces-need/README.md#openai-324) | 2 |
| 325 | [The complete Crouzeix conjecture](functional-analysis/325-the-complete-crouzeix-conjecture/README.md#openai-325) | 2 |
| 326 | [The cotype–cotype conjecture under the approximation property](functional-analysis/326-the-cotype-cotype-conjecture-under/README.md#openai-326) | 1 |
| 327 | [Markov type characterizes superreflexivity](functional-analysis/327-markov-type-characterizes/README.md#openai-327) | 1 |
| 328 | [Nonexpansive fixed points in reflexive Banach spaces](functional-analysis/328-nonexpansive-fixed-points-in-reflexive/README.md#openai-328) | 1 |
| 329 | [A counterexample to metric-entropy duality](functional-analysis/329-a-counterexample-to-metric-entropy/README.md#openai-329) | 1 |
| 330 | [A uniformly discrete counterexample to bounded approximation in Lipschitz-free spaces](functional-analysis/330-a-uniformly-discrete-counterexample/README.md#openai-330) | 1 |
| 331 | [Reflexive midpoint convexity and diamond distortion](functional-analysis/331-reflexive-midpoint-convexity/README.md#openai-331) | 7 |
| 332 | [Metric Markov cotype of ℓ1 and Hilbert-space Lipschitz extension](functional-analysis/332-metric-markov-cotype-of-l1-and-hilbert/README.md#openai-332) | 1 |
| 333 | [Smooth isometric immersions of surfaces into ℝ4](differential-geometry/333-smooth-isometric-immersions-of-surfaces/README.md#openai-333) | 1 |
| 334 | [A smooth surface metric with no local isometric immersion in ℝ3](differential-geometry/334-a-smooth-surface-metric-with-no-local/README.md#openai-334) | 1 |
| 335 | [Gromov’s integral scalar-curvature bound for simplicial volume](differential-geometry/335-gromovs-integral-scalar-curvature-bound/README.md#openai-335) | 2 |
| 336 | [Spectral scalar curvature, Urysohn width, and macroscopic dimension](differential-geometry/336-spectral-scalar-curvature-urysohn-width/README.md#openai-336) | 3 |
| 337 | [Sharp Cartan–Hadamard isoperimetry and rigidity](differential-geometry/337-sharp-cartan-hadamard-isoperimetry/README.md#openai-337) | 2 |
| 338 | [Yau's uniformization conjecture](differential-geometry/338-yaus-uniformization-conjecture/README.md#openai-338) | 1 |
| 339 | [Katok's entropy rigidity conjecture](differential-geometry/339-katoks-entropy-rigidity-conjecture/README.md#openai-339) | 1 |
| 340 | [A counterexample to the nearby Lagrangian conjecture](differential-geometry/340-a-counterexample-to-the-nearby/README.md#openai-340) | 1 |
| 341 | [Donaldson's hypersymplectic deformation conjecture](differential-geometry/341-donaldsons-hypersymplectic-deformation/README.md#openai-341) | 1 |
| 342 | [Donaldson's tamed-to-compatible conjecture](differential-geometry/342-donaldsons-tamed-to-compatible/README.md#openai-342) | 1 |
| 343 | [Symplectic ball packing in higher dimensions](differential-geometry/343-symplectic-ball-packing-in-higher/README.md#openai-343) | 1 |
| 344 | [The metric Blaschke conjecture](differential-geometry/344-the-metric-blaschke-conjecture/README.md#openai-344) | 1 |
| 345 | [Infinitely many closed geodesics on Riemannian spheres and closed three-manifolds](differential-geometry/345-infinitely-many-closed-geodesics/README.md#openai-345) | 1 |
| 346 | [Sharp singular-set bounds for stationary integral varifolds](differential-geometry/346-sharp-singular-set-bounds/README.md#openai-346) | 2 |
| 347 | [Counterexamples to stable-Morse and strong Arnold fixed-point bounds](differential-geometry/347-counterexamples-to-stable-morse/README.md#openai-347) | 5 |
| 348 | [Nonnegative-curvature Einstein classification and an L2 topological gap](differential-geometry/348-nonnegative-curvature-einstein/README.md#openai-348) | 3 |
| 349 | [The Solomon–Yau least-volume conjecture](differential-geometry/349-the-solomon-yau-least-volume-conjecture/README.md#openai-349) | 1 |
| 350 | [Yau’s nodal bounds: surfaces and higher dimensions](differential-geometry/350-yaus-nodal-bounds-surfaces-and-higher/README.md#openai-350) | 3 |
| 351 | [Scalar curvature and finite-time Ricci-flow singularities](differential-geometry/351-scalar-curvature-and-finite-time-ricci/README.md#openai-351) | 3 |
| 352 | [A finite-time singularity of Calabi flow](differential-geometry/352-a-finite-time-singularity-of-calabi-flow/README.md#openai-352) | 1 |
| 353 | [Affine Bernstein rigidity through dimension nine and a smooth dimension-ten counterexample](differential-geometry/353-affine-bernstein-rigidity-through/README.md#openai-353) | 2 |
| 354 | [The isoperimetric profile of the cubic three-torus](differential-geometry/354-the-isoperimetric-profile-of-the-cubic/README.md#openai-354) | 1 |
| 355 | [Unique tangent flows at the first surface singularity](differential-geometry/355-unique-tangent-flows-at-the-first/README.md#openai-355) | 1 |
| 356 | [Gigli’s characterization of Alexandrov curvature](differential-geometry/356-giglis-characterization-of-alexandrov/README.md#openai-356) | 2 |
| 357 | [Bi-Lipschitz coordinates at every regular RCD point](differential-geometry/357-bi-lipschitz-coordinates-at-every/README.md#openai-357) | 1 |
| 358 | [A three-manifold without conjugate points or nonpositive curvature](differential-geometry/358-a-three-manifold-without-conjugate/README.md#openai-358) | 1 |
| 359 | [Negative Kähler curvature without bounded holomorphic coordinates](differential-geometry/359-negative-kahler-curvature-without/README.md#openai-359) | 2 |
| 360 | [Weak MTW curvature gives convexity and regular optimal transport](differential-geometry/360-weak-mtw-curvature-gives-convexity/README.md#openai-360) | 2 |
| 361 | [Failure of integer-degree harmonic dimension comparison](differential-geometry/361-failure-of-integer-degree-harmonic/README.md#openai-361) | 2 |
| 362 | [Global smoothness for relativistic Vlasov–Maxwell](partial-differential-equations/362-global-smoothness-for-relativistic/README.md#openai-362) | 1 |
| 363 | [Nonuniqueness with local conservation for the hard-sphere Boltzmann equation](partial-differential-equations/363-nonuniqueness-with-local-conservation/README.md#openai-363) | 2 |
| 364 | [Kinetic limits and fluctuations over the Boltzmann lifespan](partial-differential-equations/364-kinetic-limits-and-fluctuations-over/README.md#openai-364) | 2 |
| 365 | [Joint metric and connection recovery from one boundary patch](partial-differential-equations/365-joint-metric-and-connection-recovery/README.md#openai-365) | 3 |
| 366 | [The planar Mumford–Shah regularity conjecture and local weak-L4 gradient bounds](partial-differential-equations/366-the-planar-mumford-shah-regularity/README.md#openai-366) | 1 |
| 367 | [The critical dimension for the one-phase Bernoulli problem](partial-differential-equations/367-the-critical-dimension-for-the-one/README.md#openai-367) | 1 |
| 368 | [The three-dimensional Ball–Evans approximation problem](partial-differential-equations/368-the-three-dimensional-ball-evans/README.md#openai-368) | 2 |
| 369 | [The hot spots conjecture for simply connected planar domains](partial-differential-equations/369-the-hot-spots-conjecture-for-simply/README.md#openai-369) | 1 |
| 370 | [The Lane–Emden and Hénon–Lane–Emden conjectures](partial-differential-equations/370-the-lane-emden-and-henon-lane-emden/README.md#openai-370) | 1 |
| 371 | [Stable blowup for the defocusing Schrödinger equation](partial-differential-equations/371-stable-blowup-for-the-defocusing/README.md#openai-371) | 1 |
| 372 | [Global uniqueness in smooth isotropic elasticity](partial-differential-equations/372-global-uniqueness-in-smooth-isotropic/README.md#openai-372) | 1 |
| 373 | [Nonattainment of the three-marginal Coulomb Monge problem](partial-differential-equations/373-nonattainment-of-the-three-marginal/README.md#openai-373) | 1 |
| 374 | [Sharp one-third stability of Brenier maps](partial-differential-equations/374-sharp-one-third-stability-of-brenier/README.md#openai-374) | 1 |
| 375 | [De Giorgi's conjecture in dimension eight](partial-differential-equations/375-de-giorgis-conjecture-in-dimension-eight/README.md#openai-375) | 1 |
| 376 | [Universal computation in forced Navier–Stokes flows](partial-differential-equations/376-universal-computation-in-forced-navier/README.md#openai-376) | 9 |
| 377 | [Interior $C^{1,\alpha}$ regularity for infinity-harmonic functions](partial-differential-equations/377-interior-regularity-for-infinity/README.md#openai-377) | 1 |
| 378 | [Disproof of the Exponential Time Hypothesis](theoretical-computer-science/378-disproof-of-the-exponential-time/README.md#openai-378) | 1 |
| 379 | [Euclidean tensor geometry and its applications to complexity and combinatorics](theoretical-computer-science/379-euclidean-tensor-geometry-and-its/README.md#openai-379) | 7 |
| 380 | [Strongly polynomial-time linear programming](theoretical-computer-science/380-strongly-polynomial-time-linear/README.md#openai-380) | 2 |
