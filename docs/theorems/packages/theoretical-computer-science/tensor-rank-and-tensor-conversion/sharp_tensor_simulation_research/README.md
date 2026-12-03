# A sharp √2 law for tensor simulation

**Optimal shared-label overhead, circuit comparison, and uniform binary witnesses**

Research note prepared for Vladimir Reshetnikov, with mathematical development and proof review using OpenAI ChatGPT. Dated December 1, 2026.

The complete argument is in [main.pdf](main.pdf), with editable LaTeX in [main.tex](main.tex) and [sections/](sections/). The note accepts the specified spectral-geometry results as hypotheses and proves new deductions from them. It is a human-readable mathematical proof with a reproducible computational audit, not a machine-checked formalization.

## Main result

For every field and every fixed tensor order \(k\geq2\), the exact worst-case asymptotic source-dimension coefficient for simulation by graph tensors is

\[
\boxed{\lambda_k=\sqrt{\frac{2(k-1)}{k}}.}
\]

The coefficient stays exactly the same when graph sources are enlarged to permit independent common labels shared by arbitrary subsets of the parties.

Here is the precise resource model. Fix a nonzero tensor \(T\) with each local dimension at most an integer \(n\geq2\). A graph resource is a product of independent pairwise diagonal tensors. A shared-label resource may instead use diagonal tensors on any subsets of at least two parties. Local linear maps process the source factors at their respective parties, and ordinary addition combines alternatives. A synthesis of rate \(c\) consists of exact identities

\[
T^{\otimes N}=\sum_{j=1}^{J_N}
(A_{1,N,j}\otimes\cdots\otimes A_{k,N,j})G_{N,j},
\]

where

\[
\log_nJ_N=o(N),\qquad
\max_{i,j}\log_n\dim(G_{N,j})_i\leq cN+o(N).
\]

The error is uniform over parties and alternatives. **The dimension budget is measured on each resource before the local maps.** The coefficient multiplies the logarithm of the source dimension: the permitted source size is \(n^{\lambda_kN+o(N)}\), and the number of alternatives is \(n^{o(N)}\).

Every individual tensor has an exact graph synthesis at rate \(\lambda_k\), with maps over its original field. For every \(c<\lambda_k\), a fixed finite tensor rules out rate \(c\), even with arbitrary shared-label sources and geometric border sums. Consequently

\[
\beta_k^{\mathrm G}(\mathbb F)
=\beta_k^{\mathrm H}(\mathbb F)=\lambda_k.
\]

These quantities are suprema over all finite formats and tensors. The result does not assert that some finite tensor attains the worst-case supremum. The model includes subexponentially many alternatives; it does not assert a single-source representation or deterministic quantum conversion.

## Additional results and their scope

| Result | Precise conclusion |
|---|---|
| Sharp capacity comparison | At every normalized spectral point, for every nonnegative local budget, \(\mathcal G\leq\mathcal B\leq\mathcal C\leq\lambda_k\mathcal G\leq\lambda_k\mathcal B\). Here \(\mathcal G\), \(\mathcal B\), and \(\mathcal C\) are graph, arbitrary shared-label, and unrestricted tensor capacities. |
| Dimension refinement | On a Euclidean flat of dimension \(d\geq1\), replace \(\lambda_k\) by \(\lambda_{\min(k,d+1)}\). Both bounds are sharp. Only positive-budget sites need count toward \(k\); with at most one such site the capacities vanish. |
| Exact individual rates | Each tensor's graph or shared-label synthesis rate is a maximum of its spectral value divided by the corresponding resource capacity. Exact and geometric-border rates agree and are invariant under scalar extension of the field. |
| Circuit comparison | \(\gamma_k^{\mathrm G}\leq\gamma_k\leq\lambda_k\gamma_k^{\mathrm G}\), improving Zhou's general factor \(2(k-1)/k\). This does not determine either circuit exponent, and optimality of this circuit comparison coefficient is not asserted. |
| Uniform binary family | One explicit sequence of zero-one integer tensors has its full normalized Euclidean price profile converge to the geometric median, uniformly in the field, compatible price system, Hilbert space, and placement. No effective convergence modulus is claimed. |
| Persistent lower bounds | Below the threshold, certain fixed finite tensors require exponentially many shared-label alternatives for every sequence of their tensor powers; the lower bound survives geometric border closure. This is a resource-model lower bound, not a lower bound for unrestricted arithmetic circuits. |

For the individual rate formulas, put \(a=\log_2n\). The maxima range over the normalized spectrum over the original field:

\[
\beta_{\mathrm G}(T;n)=
\max_F\frac{\log_2F(T)}{a\,\mathcal G_F(\mathbf1)},\qquad
\beta_{\mathrm H}(T;n)=
\max_F\frac{\log_2F(T)}{a\,\mathcal B_F(\mathbf1)}.
\]

The resource capacities are finite linear programs. In particular, graph capacity maximizes the weighted wire price over fractional edge allocations with incident budget one. Shared-label capacity uses analogous allocations on all subsets of at least two parties. The finite catalog argument makes these pointwise spectral optimizations work simultaneously over the entire spectrum.

### Sharp example and the exponential obstruction

Use a regular \((k-1)\)-simplex of **side length one**:

\[
x_i=(e_i-\mathbf1/k)/\sqrt2.
\]

At this placement, with unit budget at each party,

\[
C_k=\sqrt{\frac{k(k-1)}2},\qquad
G_k=B_k=\frac{k}{2},\qquad
W_k=\sqrt\pi\,\mathbb E\max_{1\leq i\leq k}Z_i,
\]

where the \(Z_i\) are independent standard normal variables. The unrestricted-to-resource capacity ratio is \(C_k/B_k=\lambda_k\), even when all shared-label arities are allowed.

For \(k\geq3\), any \(0\leq c<\lambda_k\), any field, and every \(\epsilon>0\), there is one fixed tensor \(T\), of local dimensions at most some \(n\), such that source budgets \(n^{cN+o(N)}\) force

\[
\liminf_{N\to\infty}\frac{\log_nJ_N}{N}
\geq\frac{C_k-cB_k}{W_k}-\epsilon.
\]

The same conclusion holds for geometric border sums. At the unchanged source budget \(c=1\), the displayed lower exponent is

\[
\kappa_k=\frac{C_k-B_k}{W_k},\qquad
\kappa_3=\frac2{\sqrt3}-1=0.154700538\ldots.
\]

For every positive tolerance, a fixed member of the binary family gives a witness within that tolerance. No matching upper bound on the alternative count is claimed.

### What “uniform binary family” means

The construction \(U_n^{(k)}\) specifies an integer array with entries in \(\{0,1\}\), interpreted in any chosen field, and local dimensions at most \(2^n\). For a placement \(x=(x_1,\ldots,x_k)\), write

\[
M_k(x)=\min_z\sum_i\|x_i-z\|,\qquad
D(x)=\max_{i,j}\|x_i-x_j\|.
\]

For every \(\eta>0\), there is \(n_0(k,\eta)\) such that

\[
0\leq M_k(x)-H(U_n^{(k)};x)/n\leq\eta D(x)
\quad(n\geq n_0).
\]

The same \(n_0\) works for every field, every real Hilbert space, every compatible Euclidean price system, and every placement. The proof gives no effective bound for \(n_0\). Specifying the entries of an exponentially large array is not an efficient algorithm for writing out that array.

## Assumptions and provenance

The manuscript states its imported inputs explicitly in Section 2:

1. The spectral wire metric, complete geodesic CAT(0) realization, exact star extension, and regularized capacity identity.
2. Compatible Euclidean spectral flats over every field, with the prescribed Gaussian mean-width normalization, transport inequality, and Euclidean geometric-median capacity.
3. Strict spectral comparison, with one finite comparison multiplier valid for all powers of a fixed block.
4. Sum-price bounds and their extension to fixed-placement Zariski closures over an algebraic closure.
5. Preservation of joint spectral values on every fixed finite family under field extension.

These are accepted from [the requested OpenAI preprint](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026) and [Zhou's theory](https://arxiv.org/html/2611.38525v1), in the precise scopes recorded in the manuscript. The circuit consequence additionally uses Zhou's fixed-map compiler, power homogeneity, and asymptotic-restriction comparison for concise tensors. The field-transfer input is needed for the individual-rate field-invariance and exact-versus-border assertions.

The proofs do not independently establish these imported theorems. The requested convention that the source claims are correct is maintained throughout. See [proof_audit.md](proof_audit.md) for the dependency map, specific argument checks, and scope qualifications.

## Prior results excluded from the novelty claim

The source comparison covered the requested [ProveIt theorem catalog](https://github.com/VladimirReshetnikov/ProveIt/tree/6ee205ce2636c248ea890be0ad3e5148d2a14417/docs/theorems), its [web subdirectory](https://github.com/VladimirReshetnikov/ProveIt/tree/6ee205ce2636c248ea890be0ad3e5148d2a14417/docs/theorems/web), and related primary sources. The following are credited as prior work:

- **Grünbaum and Joharinad–Jost:** Euclidean ball-expansion geometry and CAT(0) expansion results. The note supplies a self-contained finite-family proof for its tensor application; it does not claim discovery of the classical geometric expansion phenomenon.
- **Huanyi Zhou:** the median and fractional-matching capacity identities, qualitative real-tree criterion, and the earlier circuit factor \(2(k-1)/k\). The median identity and three-point capacity gap are not claimed as new.
- **Yilin Liu:** the three-party conversion to a matrix-multiplication resource and the three-tensor exponent \(3\sqrt3/4\). The \(k=3\) circuit calculation in this note is a consistency check with this prior result.
- **Petteri Kaski and Mateusz Michałek:** universal coefficient-type tensor constructions. The contribution asserted here is the full uniform geometric profile and its consequences, not the basic construction technique.
- **ProveIt's asymptotic sum package:** existing asymptotic rank and direct-sum formulas.
- **Lluis Eriksson:** the asymmetric two-cut crossing frontier.

Full bibliographic entries and primary-source links are in [references.bib](references.bib). The all-order sharp synthesis law, robustness to all shared-label arities, exact individual-rate formulas, circuit-factor improvement, and uniform geometric-profile conclusions were not found in the inspected sources. This is a documented comparison with those sources, **not a worldwide novelty or priority certification**.

## Package contents

| Path | Purpose |
|---|---|
| [main.pdf](main.pdf) | Complete readable manuscript |
| [main.tex](main.tex) | Main LaTeX source, definitions, imported inputs, interpretation, and bibliography integration |
| [sections/capacity.tex](sections/capacity.tex) | Finite-family CAT(0) estimate, capacity sandwich, and sharp simplex |
| [sections/synthesis.tex](sections/synthesis.tex) | Exact synthesis, individual spectral rates, and persistent sum obstruction |
| [sections/circuits.tex](sections/circuits.tex) | Uniform graph-catalog circuit bound and improved comparison |
| [sections/universal.tex](sections/universal.tex) | Binary construction and uniform profile proof |
| [references.bib](references.bib) | Bibliographic sources and repository snapshots |
| [source_manifest.json](source_manifest.json) | Machine-readable primary-source ledger, repository commits, and contribution scope |
| [proof_audit.md](proof_audit.md) | Proof dependencies, substantive checks, and limits of verification |
| [build.sh](build.sh) and [requirements.txt](requirements.txt) | Build helper and versions used for Python reproduction |
| [code/verify_and_plot.py](code/verify_and_plot.py) | Reproducible finite exact checks, numerical constants, and plots |
| [data/verification.json](data/verification.json) | Machine-readable audit results |
| [data/build_and_review.json](data/build_and_review.json) | Compilation, cross-reference, and rendered-page review record |
| [data/constants.csv](data/constants.csv) | Numerical constants and quadrature error estimates |
| [data/constants_table.tex](data/constants_table.tex) | Generated table included in the manuscript |
| [figures/rates.pdf](figures/rates.pdf) and [figures/rates.png](figures/rates.png) | Scientific figure in vector and raster formats |
| [CHECKSUMS.sha256](CHECKSUMS.sha256) | SHA-256 integrity checks for all other packaged files |

## Reproduction

Run these commands from the package directory:

    python3 code/verify_and_plot.py
    latexmk -pdf main.tex

The Python script requires NumPy, SciPy, and Matplotlib. The PDF build requires a LaTeX distribution with pdfLaTeX, BibTeX, latexmk, and the packages listed in the main source preamble. The script regenerates the constants table, CSV data, figures, and verification JSON before compilation.

The recorded audit passes 440 exact rational instances of the ball-proof algebra, 31 regular-simplex Gram and fractional-matching checks, a small coefficient-type construction over the integers and four finite fields, and three enumerated graph catalogs. Numerical integration checks the mean-width formulas through \(k=64\), including the exact known values at \(k=2,3\).

These are finite consistency and implementation checks. They do not prove the infinite, uniform, or asymptotic statements; those arguments are in the manuscript. Gaussian quadrature error estimates are not interval-certified error bounds. No proof assistant certificate, effective local-map algorithm, or effective uniform-convergence bound is supplied.
