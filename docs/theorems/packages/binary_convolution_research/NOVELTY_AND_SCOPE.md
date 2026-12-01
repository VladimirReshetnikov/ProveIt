# Novelty, provenance, and scope

Prepared: 30 November 2026.

## Status of the result

This archive proves a conditional mathematical consequence of an explicitly identified theorem in **openai/math**. The user requested that the repositories' claimed results be accepted as correct; that is the status of the imported existence theorem here.

The contribution developed in this archive is a simultaneous binary-convolution theorem: one sign word works for every full finite signal length, every sufficiently large cyclic size and boundary phase, and every choice of interest and nuisance coefficients. The accompanying estimates control information determinants and coefficient variance by second-order spectral errors. The bilateral model also identifies the sharp worst-case single-coefficient inflation and its asymptotic relation to binary merit factor.

The proof after the imported theorem is supplied in the paper. Its ingredients are standard Fourier diagonalization, positive-operator inequalities, Schur complements, orthogonal projection, and exact trigonometric quadrature. The synthesis and strengthened statement are developed here; **global priority, publication novelty, and the description “significant breakthrough” have not been established**. The archive does not claim resolution of a separately identified prominent open conjecture.

## Actual dependency

Three repositories were examined during the project:

| Repository | Role in this archive |
|---|---|
| [anthropics/formal-math](https://github.com/anthropics/formal-math) | Candidate-source inspection; no theorem from it is an input to the final proof. |
| [openai/math](https://github.com/openai/math) | Sole source of the nonclassical mathematical input, family 076. |
| [AxiomMath/erh-totally-real](https://github.com/AxiomMath/erh-totally-real) | Candidate-source inspection; no ERH theorem is an input to the final proof. |

No thermal-equilibrium or noncomputability construction is used.

### Imported theorem

OpenAI, *Ultraflat real Littlewood polynomials*, 5 October 2026, Theorem 1 (source label thm:main).

Repository commit:

3344da59991ed94f9ba711217b29c1d760badfa6

Pinned [theorem source](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Ultraflat-real-Littlewood-polynomials-October-5-2026/build/sections/introduction.tex) and [manuscript PDF](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Ultraflat-real-Littlewood-polynomials-October-5-2026/ultraflat-real-littlewood-polynomials.pdf).

The input asserts that, for every \(0<\varepsilon<1\), every sufficiently large integer \(n\) admits signs \(s_0,\ldots,s_{n-1}\) for which
\[
(1-\varepsilon)\sqrt n
\le\left|\sum_{j=0}^{n-1}s_jz^j\right|
\le(1+\varepsilon)\sqrt n
\qquad(|z|=1).
\]

The sign word may change with \(n\). A single infinite word whose prefixes meet these bounds is not asserted.

All six sections of this upstream manuscript were inspected. They do not explicitly state a circulant-determinant application or the nuisance-elimination theorem developed here. That observation concerns this manuscript, not every related publication.

## Relationship to established work

### Fourier reduction and approximate Hadamard matrices

**Stefan Steinerberger, “A Note on Approximate Hadamard Matrices,” Designs, Codes and Cryptography 92 (2024), 3125–3131.**  
[Author's preprint](https://arxiv.org/pdf/2402.13202).

This paper already passes from constant-flat Littlewood polynomials to binary circulant matrices with bounded condition number. It also discusses prime-order constructions whose condition numbers tend to one. Accordingly, the Fourier reduction, bounded conditioning of binary circulants, and the existence of such a prime-order subsequence are not claimed as new.

**Boris Alexeev, John Jasper, and Dustin G. Mixon, “Asymptotically optimal approximate Hadamard matrices,” Bulletin of the London Mathematical Society 58 (2026), e70525.**  
[Preprint, version 2](https://arxiv.org/html/2511.14653v2); [journal record](https://doi.org/10.1112/blms.70525).

This work obtains condition numbers tending to one in every sufficiently large dimension for unrestricted sign matrices, with a polynomial rate. Its introduction distinguishes the more restrictive circulant/ultraflat problem. The present archive retains cyclic structure and adds simultaneous boundary, signal-support, and nuisance guarantees, using the imported theorem. It supplies no comparable quantitative rate in \(n\).

### Determinants and convolution

**Richard P. Brent and Adam B. Yedidia, “Computation of Maximal Determinants of Binary Circulant Matrices,” Journal of Integer Sequences 21 (2018), Article 18.5.6.**  
[Published paper](https://cs.uwaterloo.ca/journals/JIS/VOL21/Brent/brent11.pdf); [updated preprint](https://arxiv.org/abs/1801.00399).

This paper develops the binary-circulant determinant setting, uses its Fourier product formula, and explains its connection with noisy convolutional imaging. These connections are established prior work. The all-order sharp exponential asymptotic is a consequence derived in this archive from the stronger ultraflat input.

### Merit factor and inverse filtering

**Hae-Gon Jeon, Joon-Young Lee, Yudeog Han, Seon Joo Kim, and In So Kweon, “Generating Fluttering Patterns with Low Autocorrelation for Coded Exposure Imaging,” International Journal of Computer Vision (2017).**  
[Author-hosted manuscript](https://joonyoung-cv.github.io/assets/paper/17_ijcv_generating_fluttering.pdf).

The relation between merit factor, Fourier variance, spectral minima, and deconvolution quality is already studied in this work and its 2013 predecessor. This archive does not claim that qualitative connection as a discovery. The additional result is a precise worst-case nuisance formulation, with explicit inequalities implying \((\nu_n-1)F_n\to1\) in an ultraflat family.

The inverse-matrix bounds used here are elementary forms of classical Kantorovich-type inequalities. Their application does not make the underlying inequalities new.

## Search coverage and remaining uncertainty

The search included the primary papers above, the upstream family-076 manuscript, current indexed material mentioning ultraflat polynomials and circulant determinants, and targeted Hexagon searches for matching convolution, Schur-complement, and nuisance results. No matching simultaneous theorem was identified.

This is a limited literature search. Failure to locate a matching theorem is not evidence sufficient to certify worldwide novelty. The exact scope of any claim of priority should be revisited before publication. Recent binary-circulant results located on Hexagon concern permanents and do not establish the theorem here.

## Precise interpretation of the conclusions

1. **Determinant normalization.** The conclusion is
   \[
   D_{\rm circ}(n)^{2/n}/n\longrightarrow1,
   \quad\text{or}\quad
   \log D_{\rm circ}(n)=\tfrac n2\log n-o(n).
   \]
   It does not prove \(D_{\rm circ}(n)/n^{n/2}\to1\). A subexponential deficit can still produce a vanishing unrooted ratio.

2. **Cyclic sizes.** A length-\(n\) word has unit-norm columns without overlap when the cycle size satisfies \(M\ge n\). The explicit finite-cycle merit-factor identities and their uniform asymptotics require \(M\ge2n-1\). The latter condition removes aliasing of squared spectral fluctuations.

3. **Boundary phases.** Phase zero gives real circulants; phase \(\pi\) gives real negacyclic matrices. General phases give complex unitary wraparound matrices, not real binary matrices.

4. **Full output is observed.** For a finite aperiodic input block of length \(L\), the full convolution output has length \(L+n-1\). The proof includes the output tail. It does not cover arbitrary truncation or erasure of observations.

5. **Which submatrices are controlled.** The results apply to principal Gram compressions and their Schur complements. They do not assert that every square submatrix of the original convolution matrix is nonsingular.

6. **Causality.** The argument establishes bilateral inversion and full finite-block recovery. It does not assert a causal stable inverse or that the sign polynomial is minimum phase.

7. **Infinite nuisance.** This is formulated using bounded operators and orthogonal projection onto closed nuisance spans. Finite Gaussian regression has the stated covariance interpretation. Infinite white noise must not be treated as an \(\ell^2\)-valued random vector.

8. **Rates and practical construction.** No numerical starting length, explicit rate \(\varepsilon_n\), or practical polynomial-time construction is proved here. The existence theorem permits selecting a new sign word at each length. Finite numerical examples do not establish that asymptotic existence claim.

## Verification boundary

The imported existence proof was not rebuilt or kernel checked during this project. No end-to-end Lean verification of the manuscript is claimed. The human-readable derivation explicitly separates the imported theorem from the new deductions.

Any executable checks in the archive verify the stated finite calculations and examples only. They do not prove the imported all-length theorem or replace its assumption. Internal mathematical review is not external peer review.

