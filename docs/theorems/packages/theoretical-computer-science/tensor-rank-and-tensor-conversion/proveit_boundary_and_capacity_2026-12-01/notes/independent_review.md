# Independent mathematical review

**Review date:** December 1, 2026.  
**Source snapshot:** ProveIt commit `f97b6ebdf6dc82fee04aee619f87c4768b6f09e0`.

This note records a separate AI-assisted mathematical review of the two papers in this archive. It checks deductions, hypotheses, normalization, and the relationship to the inspected sources. It is not external peer review, machine formalization, or a certification of historical priority. No unresolved mathematical obstruction was found in the arguments examined below; that assessment has the ordinary limitations of a proof review.

## 1. Spectral quantiles and their finite critical centers

### What is being extended

The motivating ProveIt source is the section on the Li heat semigroup and random laws built from zeros in [`Analysis/GeneralizedRiemannHypothesis/Article/sections/lih.tex`](https://github.com/VladimirReshetnikov/ProveIt/blob/f97b6ebdf6dc82fee04aee619f87c4768b6f09e0/Analysis/GeneralizedRiemannHypothesis/Article/sections/lih.tex). It gives a leading two-band large-deviation picture and explicitly leaves smaller-scale slack at the transition unresolved. The present paper addresses that finite-scale question for a deterministic regularly varying spectrum.

The probability model consists of independent gamma variables of fixed shape, weighted by positive spectral ordinates. Its hypotheses include a counting function regularly varying with index \(0<\alpha<p\). These hypotheses, rather than an unproved zero-location assertion, support the general probability theorems. Interpreting a gamma-product Laplace transform as a reciprocal completed \(L\)-function requires the separate factorization assumptions identified in the paper.

### Exact change of measure and the limiting law

The two-band tilt was independently checked. With lower and upper sums \(S_1,S_2\), total allowance \(M\), and quantile fraction \(\tau\), define

\[
S=S_1+S_2,\qquad D=\tau S-S_1,
\]

and choose tilted means \(\mathbb E_QS_1=\tau M\), \(\mathbb E_QS_2=(1-\tau)M\). If the band-rate shifts are \(a,b\), put

\[
\lambda=\tau a+(1-\tau)b,\qquad
\Delta=a-b,\qquad
v=\left(\frac{\tau^2}{V_1}+\frac{(1-\tau)^2}{V_2}\right)^{-1}.
\]

On the event \(S\le M,D>0\), the conditional density relative to \(Q\) is proportional to

\[
\exp\{-\lambda(M-S)-\Delta D\}.
\]

The map from the two band sums to \((M-S,D)\) has absolute Jacobian one. Substituting \(M-S=\sqrt v\,y\), \(D=z/\Delta\) into the band local limits gives the claimed independent limit: a unit exponential in \(z\), and the density

\[
h_\beta(y)=\frac{\varphi(y+\beta)}{\Phi(-\beta)}\,
\mathbf 1_{\{y\ge0\}},\qquad \lambda\sqrt v\longrightarrow\beta.
\]

The normalization was checked independently. Before multiplication by the original change-of-measure factor, its asymptotic value is

\[
\frac{\sqrt v}{\Delta\sqrt{2\pi}\sqrt{V_1V_2}}
e^{\beta^2/2}\Phi(-\beta).
\]

At \(\beta=0\), this is the half-normal law. If \(\lambda>0\) and \(\lambda\sqrt v\to\infty\), the variables \(\lambda(M-S)\) and \(\Delta D\) instead have independent unit-exponential limits; the corresponding normalization is

\[
\frac{1}{2\pi\Delta\lambda\sqrt{V_1V_2}}.
\]

### Why total-variation convergence is justified

A local central limit theorem alone would not suffice to normalize the critical-window density for negative \(\beta\), because its exponential factor can grow in \(y\). The proof includes the additional bound needed here.

For a lower-band centered deviation \(-h\), exponential tilting by \(\delta=h/V_1\) and the inequality \(x-\log(1+x)\le x^2/2\) give

\[
f_1(-h)\le \frac{C}{\sqrt n}\exp\!\left(-\frac{h^2}{2V_1}\right).
\]

When the density is nonzero, \(h\) is at most the lower-band mean, so this auxiliary tilt stays bounded. A fixed spectral annulus contains a positive multiple of \(n=N(u)\) summands with rates bounded above and below. Its characteristic-function bound proves both the uniform density supremum and the local limit, including for the bounded auxiliary tilts. The resulting critical-window integrand is dominated by

\[
C\exp\{B y-cy^2-z\},
\]

an integrable function. Dominated convergence proves the normalization; pointwise convergence of the normalized densities and Scheffé's lemma prove total variation. For the active exponential boundary, uniform density suprema and the factor \(e^{-y-z}\) suffice.

The first onset transition was also checked. Under the ordinary one-band tilt, conditioning the total leaves a Gaussian bridge fluctuation of the band mass with variance \(V_1^0V_2^0/(V_1^0+V_2^0)\), independent in the limit of a unit-exponential total slack. Truncating this Gaussian by the quantile inequality gives the stated probability \(\Phi(-\eta)\) and the corresponding truncated-normal conditional law. The divergent-center alternatives follow from tightness.

### Finite centers, signs, and nonuniversality

For the median problem with \(p=2,\alpha=1\), the independent calculation reproduced

| Quantity | Numerical value |
|---|---:|
| Leading cutoff \(c_*\) | 1.626121264897106 |
| Leading lower shift \(a_*\) | 1.424987314835869 |
| Fixed-cutoff logarithmic multiplier coefficient \(\kappa\) | 1.980862579027484 |
| Magnitude \(-\lambda'(c_*)\) | 1.836112268675451 |
| Center-displacement coefficient \(c_1=\kappa/[-\lambda'(c_*)]\) | 1.078835217661529 |
| Variance constant \(\mathcal H_*\) | 1.900781886168414 |

These values were independently reproduced from the defining one-dimensional integrals. The archive's rational interval certificate separately addresses the signs and enclosures; floating-point agreement alone is not their proof.

For \(N(T)=CT(\log(QT)-1)+O(\log(T+2))\), the positive value of \(\kappa\) places the literal cutoff \(c_*u\) on the active exponential side. The actual center shifts upward by \(c_1/\log(Qu)\), a displacement much larger than the critical width \((u\log u)^{-1/2}\). The implicit center is needed: an error estimate of fixed algebraic order in \(1/\log u\) does not establish the precision required for that window.

The continuum centering weight \(\ell+\log r\) is signed very near zero. The paper correctly uses a local implicit-function argument, not an invalid global positive-density monotonicity claim. The counting remainder produces an \(O(1/u)\) multiplier error, negligible on the critical scale.

The regular-grid comparison was checked as well. Its band-sum errors are \(O(1)\), giving \(\lambda=O(1/u)\) at the same leading \(c_*\), and hence a half-normal law there. This proves that the regular-variation index and the leading critical cutoff do not determine the boundary law.

Regular variation alone does not guarantee that every critical-window parameter can be attained by a sharp cutoff: large ordinate multiplicities can jump over the window. The general theorem appropriately assumes convergence of the exact finite multiplier. The stronger logarithmic counting hypothesis controls such jumps.

### Novelty bounds

The saddlepoint/endpoint crossover, complementary-error-function factor, exponential tilting, and local-limit methods are established techniques; see, for example, [NIST DLMF §2.4](https://dlmf.nist.gov/2.4) and [§7.20](https://dlmf.nist.gov/7.20). Their general invention is not claimed here. The specific contribution examined is the joint spectral-quantile calculation, its relative prefactors, the exact finite centering, and the explicit logarithmic displacement that changes the law at the nominal transition. Searches in the inspected source tree did not locate these conclusions already stated there. That is a bounded nonduplication check, not a worldwide priority proof.

## 2. Tagged hypergraph extraction and minimal spectral prices

### Classical input and arbitrary fields

[Vrana–Christandl, *Entanglement distillation from Greenberger–Horne–Zeilinger shares*](https://arxiv.org/pdf/1603.03964), Theorems 1 and 3, was checked against the proof. It establishes the complex hypergraph minimum-cut rate and supplies the integer general-position orthogonal representation used in the construction. Its final discussion includes unequal share dimensions. Parallel hyperedges are allowed.

The manuscript proves, rather than silently attributes, the arbitrary-field extension. For polynomial local maps with leading term \(z^aS\), the coefficient of \(z^{an}\) in the \(n\)-fold tensor power is exactly \(S^{\otimes n}\). Expanding the local polynomial maps expresses that coefficient as a sum of \(O(n^{k-1})\) local restrictions of \(T^{\otimes n}\). A globally tagged direct sum implements their sum. When \(T\) extracts a binary full-party diagonal, only \(O(\log n)\) extra copies supply these tags.

This argument is valid in every characteristic and requires no evaluation or interpolation over the field. In the integer orthogonal-representation construction, integers specify exponents, while surviving tensor coefficients are one. Exponents are not reduced modulo the field characteristic. Fiber injectivity at every party follows from general position, and a connected network supplies the binary diagonal needed for the tags. The proof fixes the share dimension before taking the coefficient-extraction asymptotic limit, then lets the share dimension grow; dependence of polynomial degrees on that fixed dimension is therefore harmless.

### The tagged-library rate and global boundary

The extraction formula's upper bound correctly uses subadditive partition rank. It does not assume an unproved direct-sum identity for subrank. The lower bound fixes a rational mode type before taking powers, so it only invokes the asymptotic minimum-cut formula for one fixed network tensor. The shared mode tags allow the separate extractions to be assembled. The multinomial entropy term and the log-sum-exp dual then follow by the stated variational calculation.

The minimal spectral-boundary proof was checked in both directions:

1. Applying any global spectral point to products of shares gives all nonnegative linear-support inequalities of the cut dominant \(P=\operatorname{conv}\{\delta_C\}+\mathbb R_+^E\). Thus every attained price vector lies in \(P\).
2. Every minimal point of this upper-closed rational polyhedron has a strictly positive rational supporting normal. Summing its active inequality normals proves this and gives a bounded rational face; rational minimal points are dense.
3. For rational minimal \(\alpha\), the constructed diagonal-mode library has spectral evaluation \(z(\beta)=\sum_e a_e q^{\beta_e}\), strictly convex with gradient at \(\alpha\) proportional to its positive supporting normal. Hence \(\alpha\) is its unique minimizer on \(P\).
4. Strassen subrank duality supplies a global spectral point attaining that minimum. The source has subrank at least two by construction, so the stated duality hypothesis is satisfied. Uniqueness forces its full price vector to be \(\alpha\). Compactness extends attainment to irrational minimal points.

This proves actual simultaneous attainment by one global spectral point, not only membership in a convex hull of evaluations. It does not classify all nonminimal prices or the entire tensor spectrum.

### Algorithmic, activation, and catalytic consequences

The conditional-gradient computation uses the correct linear oracle: minimum cut with nonnegative hyperedge weights. The curvature bound, diminishing-step error estimate, and primal/dual gap certificate were checked. These are guarantees for computing the regularized rate from a succinct source description; they do not claim efficient synthesis of an optimal extraction protocol.

For first activation, fewer than the minimum number of edges needed for a connected spanning hypergraph leave every mode block disconnected, so its full-party subrank is one. At the first connected size, each connected block is edge-minimal and has a cut crossing one share. Matching upper and lower bounds give its exact subrank. Counting those blocks yields the claimed first-activation identity. No general exact finite-power formula for arbitrary cyclic networks is asserted.

The strict catalytic endpoint argument uses a genuine vanishing prefactor. Two distinct active optimal cut profiles have a centered difference of positive variance under the Gibbs mode law. The central limit theorem gives the required expectation tending to zero. Partition rank after tensoring by a fixed catalyst is bounded by its ordinary rank times the source partition rank; iterating an exact-return conversion then excludes the endpoint. The telescoping catalyst establishes every integer strictly below it. The proof applies to exact algebraic restriction with a finite catalyst returned exactly. In the complex specialization, no success-probability lower bound is claimed.

### The complex noncrossing antecedent

There is an important alternative derivation of the **complex** minimal-boundary conclusion from recent work. [Vrana–Zuiddam, *The asymptotic spectrum of tensors is connected*](https://arxiv.org/html/2611.34664v1), Theorems 6.6 and 6.8 and Corollary 6.15, construct global spectral points from noncrossing cut families.

Every minimal point of the cut dominant has a laminar cut representation. To see this, choose a strictly positive supporting normal and express the point using minimum cuts for that weight. Orient cuts to omit one fixed root. Hyperedge cut-incidence vectors satisfy submodularity. For crossing minimum cuts, positivity of the normal forces equality in that inequality, so uncrossing preserves the represented vector. Maximizing the finite potential \(\sum_C\lambda_C|C|^2\) eliminates crossing pairs and gives a laminar representation.

The recent functional construction applies to hyperedge GHZ networks as well as graph networks. Across a crossing hyperedge, the support is the span of matching-label vectors. Simultaneous label permutations, together with diagonal phases on an inside leg paired with inverse phases on an outside leg, stabilize the tensor and act irreducibly on that support. Internal hyperedges contribute invariant one-dimensional supports. Products of these actions establish the required cut irreducibility. The noncrossing functional therefore evaluates as the weighted product of cut ranks and realizes the laminar price vector.

Consequently, the complex boundary statement should not be advertised as spectral existence inaccessible from that recent antecedent. The manuscript's exposing-source proof is independent of it, and its arbitrary-field scope is broader than that complex-quantum derivation. The complete tagged-library formulation and its stated consequences remain a useful combined theorem, but the bounded literature check cannot certify first discovery. The single-network minimum-cut theorem, the ProveIt tree specializations, and the general noncrossing constructions retain their explicit prior-work credit.

## 3. Scope of the assessment

The reviewed proofs use established external theorems, including the integer orthogonal-representation theorem, diagonal partition rank, and Strassen spectral duality. Those dependencies are explicit. Numerical checks and figures illustrate or verify computations; they do not replace the analytic proofs. The results are proposed research contributions with detailed proofs and a source audit, not a formal proof of RH/GRH, a matrix-multiplication breakthrough, or an externally certified claim of historical priority.
