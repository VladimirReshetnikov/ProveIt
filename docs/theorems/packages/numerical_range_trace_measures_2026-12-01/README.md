# Hilbert-Schmidt perturbation bounds and numerical-range trace measures

**Research paper and reproducibility package — December 1, 2026.**

The paper proves stronger perturbation estimates from the numerical-range ideas in the ProveIt theorem collection. Its central step is an alternating-transpose tensor contraction that replaces every nuclear norm of a perturbation with its Hilbert-Schmidt norm while retaining one universal constant at every derivative order.

Start with **[paper.pdf](paper.pdf)** for the full statements, proofs, examples, and literature comparison. The editable source is **[paper.tex](paper.tex)**.

## Main results

Let `||E||HS` denote the unnormalized Hilbert-Schmidt norm, the square root of the sum of the squared singular values. The paper takes the catalogued numerical-range inequality with constant `C = 2` as an accepted premise. Every result also holds with `C = 1 + sqrt(2)` using the classical Crouzeix-Palencia theorem.

### Derivatives and Taylor remainders

For arbitrary finite complex matrices and a scalar function holomorphic near the numerical range of `A`, the paper proves

\[
\|D^k f(A)[E_1,\ldots,E_k]\|_{p_k}
\le C\max_{W(A)}|f^{(k)}|\prod_{j=1}^k\|E_j\|_{\mathrm{HS}},
\]

where the output norm is Hilbert-Schmidt at odd orders and the operator norm at even orders. The operator-norm conclusion therefore holds at every order. The corresponding order-`k` Taylor remainder has the ordinary factor `C/k!`, with the derivative supremum taken over the convex hull of the two endpoint numerical ranges.

The same mechanism gives bounds for rectangular ordered perturbation chains and for the distant blocks of functions of upper bidiagonal block matrices. Compared with the preceding catalogue package, the direction factor improves by `r^(k/2)` when a repeated direction has `r` equal nonzero singular values. This is a comparison of bounds, without an assertion that either bound is attained in those examples.

### Even-order boundary trace measures

Let `A` be any bounded operator on a complex Hilbert space, let `E` be Hilbert-Schmidt, and set

\[
K=\overline{\operatorname{conv}(W(A)\cup W(A+E))}.
\]

For every positive even order `k`, the Taylor remainder after terms of degree `k-1` is trace class. There is one finite complex measure `mu_k`, independent of the test function, supported on the boundary of `K`, such that

\[
\operatorname{Tr}\mathcal R_k(f;A,E)
=\int_{\partial K} f^{(k)}(z)\,d\mu_k(z),
\qquad
\|\mu_k\|_{\mathrm{TV}}\le\frac{C}{k!}\|E\|_{\mathrm{HS}}^k.
\]

The measure has total mass `Tr(E^k)/k!`. It can be complex and nonunique; positivity and absolute continuity are not asserted. The proof covers arbitrary Hilbert spaces, including the infinite-dimensional case.

### Relative regularized determinants and obstructions

For finite matrices, the measure gives a globally normalized holomorphic logarithm of the relative order-`k` regularized determinant outside `K`. Its modulus is bounded by

\[
\frac{C}{k}\left(\frac{\|E\|_{\mathrm{HS}}}{\operatorname{dist}(w,K)}\right)^k.
\]

The conclusion does not require the associated resolvent perturbation to have operator norm below one. Two exact examples also show why the hypotheses and constants matter: the best universal second-order trace-remainder coefficient lies between `1/sqrt(2)` and `1`, and the endpoint spectra alone are insufficient as a support set for the measure.

## Provenance and scope

The inspected ProveIt revision is:

```text
6e4c1b0ad349b87f47aef34b7dc7f0c490c9a523
```

The source collection includes `docs/theorems/web`. The accepted constant-two input comes from OpenAI family 325, and the preceding package `rank_spectra_and_operator_bounds_2026-12-01` supplies the convex-sum divided-difference idea and the nuclear-norm bounds being strengthened here. Exact source locations and bibliographic references are recorded in **[sources.json](sources.json)** and in the paper.

The first-derivative bound is already in the preceding package and is recovered here as a special case. Higher-order spectral-shift formulas and the Hahn-Banach/Riesz representation method also have substantial prior literature. The proposed addition is the stronger all-order Hilbert-Schmidt contraction, its even-order localization to the actual numerical-range hull, and the resulting determinant bound. The novelty assessment is limited to the inspected catalogue and cited primary sources; this package does not establish worldwide priority.

The paper gives proofs of the deductions from its stated premise. The computation files supply independent checks of finite instances. They are not a formal proof-assistant development, and the package makes no claim of independent human review.

## Files

| File or directory | Purpose |
| --- | --- |
| `paper.pdf` | Compiled research paper with complete deductions and examples. |
| `paper.tex` | Editable LaTeX source. |
| `sources.json` | Source pins and provenance. |
| `requirements.txt` | Python dependencies for reproduction. |
| `code/verify_perturbation.py` | Exact chain, derivative, trace, and obstruction checks; seeded floating-point diagnostics. |
| `code/verify_extensions.py` | Exact checks for measure mass, the endpoint-spectral obstruction, and determinant coefficients. |
| `code/make_figure.py` | Recreates the numerical-range figure from explicit analytic geometry. |
| `code/build_pdf.py` | Rebuilds the PDF from the LaTeX source. |
| `verification/` | Recorded JSON results and a precise account of what was checked. |
| `figures/` | PDF/PNG geometry figure and its underlying parameters. |
| `SHA256SUMS.txt` | Checksums for every other supplied file. |

The review record in `verification/proof_review.md` states the mathematical
points checked in two separate AI reviews. `verification/latex_build.json`
records a successful three-pass PDF build with no final LaTeX warnings.

## Reproduce the package

Run the following commands from this directory. Python 3 and the dependencies in `requirements.txt` are needed for the checks and figure. PDF regeneration additionally requires a working LaTeX installation with the packages imported by `paper.tex`.

```bash
python3 -m pip install -r requirements.txt
python3 code/verify_perturbation.py --output verification/verification.json
python3 code/verify_extensions.py
python3 code/make_figure.py
python3 code/build_pdf.py
```

The PDF build script uses the local TeX installation without downloading files.
If its prebuilt format or font map is missing but the needed TeX sources are
installed, the script creates temporary local replacements. The supplied PDF
is ready to read without running any of these commands. Checksums describe
the supplied artifacts; rebuilding can change PDF metadata and runtime fields.

The two verification programs stop on a failed assertion. The recorded results contain **15 exact named checks in the first program and 10 in the supplemental program**, together with a separately recorded exact lower-bound obstruction. There are also **120 seeded numerical matrix cases** and **60 additional scalar trace-bound comparisons**. Every recorded check passed. See **[verification/README.md](verification/README.md)** for the breakdown, assumptions, and limits of these checks.

The universal arguments are in the paper and do not depend on the numerical experiments. The scripts do not reprove the accepted numerical-range theorem, certify research priority, or settle the open optimal-constant and odd-order trace questions discussed in the paper.
