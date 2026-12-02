# Proof audit and scope record

This record accompanies **A sharp √2 law for tensor simulation**. It documents the mathematical dependencies, the specific proof issues reviewed, the finite checks performed by the supplied script, and the novelty exclusions. It is not a formal proof certificate or an independent proof of the imported results.

The statements below refer to the named theorems and lemmas in the manuscript, avoiding section-number dependence if the layout changes.

## 1. Status of the argument

The manuscript gives human-readable proofs of its deductions from explicitly accepted spectral-geometric inputs. The user's requested assumption that all claimed source results are correct is maintained. No Lean, Isabelle, Coq, or other proof-assistant formalization is included.

The central claimed deduction is the exact universal synthesis coefficient

\[
\lambda_k=\sqrt{2(k-1)/k}
\]

for every fixed order \(k\geq2\) over every field. The operational model permits subexponentially many local images of graph or arbitrary shared-label resources. It measures incident local dimensions at the source, before arbitrary local linear maps. The worst-case statement is a supremum over finite tensors and formats.

The supporting deductions are the sharp pointwise capacity comparison; exact individual spectral rate formulas with field invariance and equality of exact and geometric-border rates; an improved graph-to-general circuit comparison; a uniform binary realization of all Euclidean median profiles; and a fixed-tensor exponential obstruction below the source threshold.

## 2. Imported hypotheses and dependency map

The OpenAI source is [Euclidean geometry in the asymptotic spectrum of tensors, November 24 edition](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026). Zhou's source is [Asymptotic Spectral Geometry and the Complexity of Tensors](https://arxiv.org/html/2611.38525v1). Exact bibliographic details are in [references.bib](references.bib).

| Input | Scope used in the note | Conclusions that need it |
|---|---|---|
| I1: spectral metric, exact star extension, and complete CAT(0) realization | Each spectral point admits the required wire pseudometric and star upper bound; the regularized capacity identity has the compatible-extension scope stated in the manuscript. Zhou's Theorem 3.24 supplies the real-budget median formulation. | Capacity sandwich and all universal upper comparisons |
| I2: Euclidean spectral flats | Every field admits compatible Euclidean prices on whole Hilbert flats, with the specified Gaussian diagonal normalization, transport inequality, and Euclidean median capacity. | Sharp examples, persistent lower bounds, uniform binary profile |
| I3: strict spectral comparison | If all normalized spectral values of \(A\) are strictly below those of \(B\), one fixed positive integer \(K\) works in \(A^{\otimes m}\preceq\Delta(K)\otimes B^{\otimes m}\) for every \(m\geq1\). | Exact synthesis and circuit transfer |
| I4: sums and algebraic closure | A sum costs at most the maximum branch price plus the full-diagonal premium; fixed-placement sublevel bounds survive the relevant Zariski closures over an algebraic closure. | Lower bounds for alternatives and geometric-border obstructions |
| I5: joint spectral field transfer | Scalar extension preserves the possible joint spectral values of every fixed finite family of ground-field tensors. | Individual rate invariance under field extension and equality of exact and geometric-border rates |
| Zhou's circuit compiler | Lemma 2.18 controls fixed local maps, Lemma 2.19 gives power homogeneity, and Proposition 2.21(2) gives asymptotic-restriction monotonicity for concise tensors. | Circuit comparison only |

The capacity lower examples, operational lower bound, and binary profile do not replace the geometric input with numerical evidence. The strict-comparison multiplier is existential and can depend on the chosen block. No effective bound for it is used or asserted.

### Extension scope checked

The Euclidean median argument preserves prices on the **whole flat** when extending by a new center. After CAT(0) completion, that flat is closed and convex, so projection of the center onto the flat does not increase terminal distances. Extending only a finite terminal set would not justify this projection. The manuscript explicitly records the whole-flat condition.

### Closure and field scope checked

Geometric border means Zariski closure over an algebraic closure, separately for each fixed tensor-power exponent and fixed source budgets. For ground-field lower witnesses, one may first choose the Euclidean system over the algebraic closure and restrict it to the ground field. For the individual-rate identities, I5 is applied to the finite family consisting of \(T\), the binary wires, and the binary shared labels. This is the needed joint statement, not merely equality of individual scalar ranges.

## 3. Finite-family CAT(0) ball proof

The lemma starts with \(d(x_i,x_j)\leq\rho_i+\rho_j\) and finds a common center after expansion by \(\lambda_k\).

The following points were checked in the human-readable proof:

1. **Zero radii.** If \(\rho_i=0\), the center \(x_i\) works with expansion one. Division by radii is used only after this case is removed.
2. **Existence without properness.** The function
   \[
   f(z)=\max_i d(z,x_i)^2/\rho_i^2
   \]
   is uniformly strongly geodesically convex. The midpoint inequality makes any minimizing sequence Cauchy. Completeness gives a minimizer; local compactness or compact metric balls are not assumed.
3. **Supporting weights.** Separation of the convex upper image of the functions \(f_i\) from the open lower orthant gives a nonzero nonnegative normal. Normalizing it gives weights supported on active constraints. Closedness of the upper image is unnecessary for this separation.
4. **Barycentric normalization.** Rescaling the supporting weights by \(\rho_i^{-2}\) produces weights \(\alpha_i\) for which the minimizer is a CAT(0) squared-distance barycenter.
5. **Variance inequality.** It follows directly from squared-distance convexity and minimality; averaging it at the sites gives
   \[
   E(z_*)\leq\sum_{i<j}\alpha_i\alpha_jd(x_i,x_j)^2.
   \]
6. **Finite-support algebra.** With \(m\) positive weights,
   \[
   D=\sum_i\alpha_i\rho_i^2,\quad R=\sum_i\alpha_i\rho_i,\quad
   A=\sum_i\alpha_i^2\rho_i^2,
   \]
   one obtains
   \[
   t^2D\leq D+R^2-2A\leq(2-2/m)D.
   \]
   The two inequalities used are \(A\geq R^2/m\) and \(R^2\leq D\). The single-active-weight case is handled separately and has \(t=0\).
7. **Dimension and sharpness.** In Euclidean dimension \(d\), Carathéodory's theorem permits at most \(d+1\) supporting gradients. A side-one regular simplex with radii \(1/2\) attains the coefficient.

The geometric expansion phenomenon and Euclidean constant are prior work; the note credits Grünbaum and Joharinad–Jost. This proof is included to make the tensor deduction self-contained at the geometric step.

## 4. Capacity sandwich and shared-label sharpness

The graph capacity is a fractional matching linear program. Its dual assigns radii \(\rho_i\geq0\) with \(\rho_i+\rho_j\geq d_{ij}\), minimizing \(\sum_iw_i\rho_i\). Feasibility, boundedness, and finite-dimensional linear programming give an optimal dual vector. Applying the ball lemma and the star bound gives

\[
\mathcal C\leq\lambda_k\mathcal G.
\]

The inclusions \(\mathcal G\leq\mathcal B\leq\mathcal C\) are consistent with the precise pre-map source budget. A star resource supplies a common label, giving its price bound at every center. Fractional resource allocations are realized asymptotically by rounding all logarithmic label dimensions downward.

The sharp example uses **side length one throughout**:

\[
x_i=(e_i-\mathbf1/k)/\sqrt2,\quad
C_k=\sqrt{k(k-1)/2},\quad G_k=B_k=k/2.
\]

The graph certificate assigns weight \(1/(k-1)\) to every edge. To show that larger shared labels do not improve \(B_k\), take any \(s\)-vertex subset and a closed polygon through its vertices. Twice the range of any linear projection is bounded by the polygon's total projected variation. Gaussian averaging gives mean width at most half its perimeter, hence at most \(s/2\). Summing against the incident resource budgets gives \(B_k\leq k/2\), with equality already supplied by pair labels.

The full-simplex diagonal price is

\[
W_k=\sqrt\pi\,\mathbb E\max_{i\leq k}Z_i.
\]

This normalization matters: it assigns a segment its length. Formulas for a unit-circumradius simplex would differ; the package uses unit side length.

## 5. Uniform spectral catalog and exact synthesis

Pointwise capacity comparisons do not by themselves produce one resource that works at every spectral point. The proof uses the direct-sum catalog of all integer graph widths \(b_{ij}\geq0\) with each incident sum at most \(L\). For fixed \(k\), the branch count satisfies

\[
M_L\leq(L+1)^{\binom{k}{2}}.
\]

Flooring an optimal fractional edge allocation loses at most \(\binom{k}{2}\) in logarithmic price because every normalized binary-wire price is at most one. The resulting lower bound for the catalog is uniform over the entire spectrum. A full diagonal gives \(\mathcal C_F(\mathbf1)\geq1\), so the capacity sandwich also provides the uniform denominator bound \(\mathcal G_F(\mathbf1)\geq1/\lambda_k\).

For any \(c>\lambda_k\), sufficiently large fixed block length \(h\) makes the catalog strictly dominate \(T^{\otimes h}\) at every spectral point. Input I3 then supplies \(K_h\) independent of the number of block repetitions. Expanding the catalog and the full diagonal produces an ordinary sum of graph images.

The boundary rate \(\lambda_k\) requires a further diagonal choice; the manuscript does not infer it merely from the infimum of larger rates. It takes \(c_s\downarrow\lambda_k\), block lengths \(h_s\to\infty\), and thresholds large enough that both \(h_s/N\) and \((\log K_s)/N\) vanish. The catalog contribution \(\log M_{L_s}/h_s\) vanishes because its size is polynomial in \(L_s\) for fixed \(k\).

For a remainder of fewer than \(h_s\) factors, the rank bound \(n^{(k-1)h_s}\) supplies simple terms. These are absorbed into the output local maps without increasing source dimensions. They increase only the number of alternatives by a subexponential factor. Thus the construction applies to all tensor powers, with finitely many initial cases handled separately.

For arbitrary shared labels, the analogous integer catalog has at most

\[
(L+1)^{2^k-k-1}
\]

branches. That is polynomial in \(L\) for fixed \(k\), and the rounding loss is at most \(2^k-k-1\). This yields the individual shared-label rate formula as well as the graph formula.

The maximum in each individual formula exists: the spectrum is compact in its evaluation topology, the finite linear-program capacity values are continuous, and the denominators are uniformly positive. No computational procedure for finding a maximizing spectral point is claimed.

## 6. Lower bounds and border stability

A near-capacity simplex witness is first selected as one fixed finite tensor \(T\). Multiplicativity gives \(H(T^{\otimes N})=NH(T)\). Every shared-label branch with source budget \(n^{cN+o(N)}\) has price at most \((cN+o(N))(\log_2n)B_k\). The sum premium is \(W_k\log_2J_N\). Rearranging gives

\[
\liminf_N\frac{\log_nJ_N}{N}
\geq (C_k-cB_k)/W_k-\epsilon.
\]

The fixed-placement closure input extends the upper bound on branch sums to geometric border synthesis. The proof does not assume that border tensors have exact decompositions with the same finite bounds.

The witness stays fixed as \(N\) varies. This is the reason the obstruction is more than a parameter count for an independently chosen generic tensor at each larger format. The theorem permits a different witness for a different requested tolerance or budget. It does not assert that one fixed finite tensor attains the exact extremal capacity ratio.

At unchanged budget \(c=1\), the formula for \(\kappa_k\) and its Gaussian asymptotic follow analytically. The numerical table illustrates them. A matching upper bound for the number of summands, or a complete dimension-versus-summands tradeoff, is not proved.

## 7. Circuit proof: uniformity and conciseness

The circuit argument was checked separately from the synthesis argument. It does not use a false assumption that general arithmetic circuit complexity is submultiplicative under Kronecker products.

The key uniform estimate ranges over graphs that vary with a large budget \(H\). For a fixed integer mesh parameter \(Q\), round upward:

\[
a_{ij}=\left\lceil Qb_{ij}/H\right\rceil,\qquad
s=\left\lceil H/Q\right\rceil.
\]

There are only finitely many possible \(a\), their incident sums are at most \(Q+k-1\), and \(b_{ij}\leq sa_{ij}\). Therefore \(G(b)\) is a coordinate restriction of \(G(a)^{\otimes s}\). A finite set of base graphs gives a common large-power threshold. Taking \(H\to\infty\) first and then \(Q\to\infty\) justifies the uniform estimate.

Powers of the graph catalog expand into graph branches. Computing these separate branch polynomials and adding them proves

\[
\widetilde C(\mathcal U_L)\leq M_L\,2^{L\gamma_k^{\mathrm G}}.
\]

The imported monotonicity under asymptotic restriction is applied only after checking conciseness. Graph tensors are concise, and a direct sum of concise tensors is concise because each one-leg flattening is a direct sum of full-row-rank matrices. An arbitrary target is compressed to a concise tensor, and the fixed-map compiler adds at most the local input-dimension term. The elementary lower bound \(\gamma_k^{\mathrm G}\geq1\) absorbs that term.

The conclusion improves the general comparison factor; it does not prove optimality of the coefficient for circuit exponents. Nor does it identify the hardest graph format or produce optimal circuits. At \(k=3\), the bound \(3\sqrt3/4\) obtained from \(\gamma_3^{\mathrm G}=9/8\) is already Liu's result.

## 8. Uniform binary profile: field and placement quantifiers

The coefficient-type tensor \(C(p,m)\) puts a type label only on the first party. Each tuple of words has exactly one admissible type, and its entry is one. A first-party map weighting the type by the corresponding coefficient monomial restricts \(C(p,m)\) to \(T^{\otimes m}\). The coefficient identity is valid in every field, including finite characteristic: it uses no division, interpolation, or factorial denominators.

The construction chooses \(h_n\), \(p_n=2^{h_n}\), and \(m_n\) so that the type overhead fits within the first party's \(n\)-bit budget. The proof checks

\[
h_n\to\infty,\qquad h_nm_n/n\to1.
\]

Every fixed finite tensor format can consequently be encoded with an asymptotically negligible loss. This is a universal family, not a family selected after learning the tensor's coefficients.

Uniformity across fields requires more than compactness of a single field's spectrum. The proof takes an ultraproduct of a proposed counterexample sequence of fields and compatible Euclidean systems. Only tensors and local maps with fixed finite coefficient formats are used in defining the ultraproduct system. Polynomial restriction identities therefore pass on an ultrafilter-large set. Products, direct sums, prescribed wire and diagonal values, and compatibility also pass to the real ultralimits.

After translating and normalizing placements to diameter one, their affine spans have dimension at most \(k-1\); a subsequence has fixed affine dimension. The corresponding normalized placements form a compact set in that fixed Euclidean space. The transport bound controls movement to the limit configuration uniformly for a fixed witness format. The capacity identity over the ultraproduct field then contradicts a persistent gap.

This establishes a common \(n_0(k,\eta)\) for all fields and compatible systems. The proof does not supply an effective modulus. The use of an ultrafilter is part of an existence proof, not a finite algorithm.

## 9. Computational checks actually included

The reproducible script is [code/verify_and_plot.py](code/verify_and_plot.py), and the recorded outcome is [data/verification.json](data/verification.json).

| Check | Recorded coverage | What it checks |
|---|---|---|
| Ball-proof algebra | 440 deterministic pseudorandom instances, \(2\leq k\leq12\) | Exact rational equality of the pairwise expansion and the nonnegative slack certificate |
| Simplex identities | 31 orders, \(2\leq k\leq32\) | Exact rational Gram identities, unit edge lengths, and the uniform fractional-matching certificate |
| Coefficient-type restriction | 320 comparisons: 64 word tuples over the integers and modulo 2, 3, 5, 7 | A small explicit type construction reproduces the desired power coefficients |
| Small graph catalogs | \((k,L)=(2,4),(3,4),(4,3)\) | Enumerated counts 5, 42, and 214, each within the stated polynomial bound |
| Gaussian mean widths | \(2\leq k\leq64\) | Numerical consistency with \(W_k\leq k/2\), \(W_2=1\), \(W_3=3/2\), and \(\kappa_3=2/\sqrt3-1\) |
| Generated artifacts | Constants CSV, LaTeX table, PDF and PNG plot | Reproducibility of the numerical illustration |

The script uses exact Python rational arithmetic for the algebra and simplex checks. The coefficient check is integer arithmetic plus modular reduction; “integers” here describes an arithmetic check, not an additional field. The Gaussian computation uses floating-point SciPy quadrature on a truncated integral. Its reported error is a numerical quadrature estimate, not an interval certificate or a rigorous total tail-error bound.

These finite checks support confidence in formulas and implementation. They do not establish the imported theorems, the general ball lemma, spectral compactness, ultraproduct closure, field transfer, convergence uniformity, or the asymptotic synthesis conclusions. Those claims depend on the mathematical arguments and stated inputs.

To reproduce:

    python3 code/verify_and_plot.py
    latexmk -pdf main.tex

## 10. Novelty exclusions and remaining limitations

The inspected sources include the requested ProveIt theorem catalog and web collection, the OpenAI tensor-geometry preprint, Zhou, Liu, Kaski–Michałek, and the cited geometric and crossing-frontier literature. The manuscript intentionally excludes the following from its novelty claim:

- Grünbaum's Euclidean expansion constant and the CAT(0) expansion work of Joharinad–Jost.
- Zhou's geometric-median and fractional-matching capacities, real-tree criterion, three-point capacity gap, and previously established circuit factor.
- Liu's three-party matrix-multiplication-resource conversion and three-tensor exponent \(3\sqrt3/4\).
- Kaski–Michałek's universal coefficient-type construction method.
- The existing direct-sum and asymptotic-rank formulas in ProveIt's asymptotic sum package.
- Eriksson's asymmetric two-cut crossing frontier.

The asserted tensor deductions were not located in these inspected sources. This is a source-comparison statement, not proof that no equivalent result exists elsewhere.

The package claims neither efficient constructive local maps for the upper simulation theorem nor an effective uniform-profile convergence rate. The exact universal synthesis coefficient is sharp; the circuit comparison coefficient is not claimed sharp. No exact value of the unrestricted circuit exponent, matching alternative-count upper bound, or formal verification certificate is supplied.
