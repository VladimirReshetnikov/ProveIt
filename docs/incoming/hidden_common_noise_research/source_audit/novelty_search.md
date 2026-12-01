# Literature and novelty search

Search date: **November 30, 2026** (user-facing date, America/Los_Angeles).

This is a targeted literature check, not an exhaustive priority search. Failure to find a matching statement does not establish that it has never appeared. The present contribution should be described as a proved extension of a specified repository theorem, with novelty subject to independent review.

## Primary sources inspected

1. **OpenAI, _Sharp binary-information contraction on the discrete cube_**, September 24, 2026. Repository manuscript directory:
   <https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Sharp-binary-information-contraction-on-the-discrete-cube-September-24-2026>
   The lead investigator inspected the repository text; this independent check also consulted the manuscript's publicly rendered theorem statements. The imported result is fixed-rate, independent coordinate noise. The balanced specialization supplies the contraction used in the new argument. The independent reviewer did not rebuild its Lean dependency closure.

2. **Jacek Chudziak, Dorota Głazowska, Justyna Jarczyk, and Witold Jarczyk**, “On weighted quasi-arithmetic means which are convex,” _Mathematical Inequalities & Applications_ **22**(4) (2019), 1123–1136, DOI **10.7153/mia-2019-22-77**.
   Primary full text: <https://files.ele-math.com/articles/mia-22-77.pdf>.
   The title page and Theorem 5 were inspected. Theorem 5 characterizes the convexity of a quasi-arithmetic mean through the concavity of `[(phi')^2/phi''] o phi^{-1}`, equivalently of `phi'/phi''`, under the stated smoothness hypotheses. Our entropy-radius convexity proof is a specialization of this known mechanism. It must not be advertised as a newly invented general convexity principle.

3. **Zsolt Páles and Paweł Pasteczka**, “On the Jensen convex and Jensen concave envelopes of means,” _Archiv der Mathematik_ **116** (2021), 423–432; published online October 30, 2020.
   Primary article: <https://link.springer.com/article/10.1007/s00013-020-01544-2>.
   The abstract, definitions, and convexity characterization were inspected. This gives further established context for the means-theoretic part of the argument.

4. **Gowtham R. Kumar and Thomas A. Courtade**, “Which Boolean Functions are Most Informative?”, arXiv:1302.2512; ISIT 2013, DOI **10.1109/ISIT.2013.6620221**.
   Primary records: <https://arxiv.org/abs/1302.2512> and <https://ieeexplore.ieee.org/document/6620221/>.
   The abstract and problem statement concern a memoryless binary symmetric channel with a fixed crossover probability. They establish the original setting, not the extension to one shared random crossover probability.

5. **_Remarks on the Most Informative Function Conjecture at fixed mean_**, primary author-hosted manuscript:
   <https://www.cs.cmu.edu/~odonnell/papers/continuous-most-informative-function.pdf>.
   The introduction and fixed-mean discussion were inspected. The paper explains that certain stronger fixed-mean conjectures fail. It does not supply the common-random-parameter theorem developed here. This source reinforces the need to state the balance restriction carefully.

6. **_Generalization of Mrs. Gerber's Lemma_**, arXiv:1409.1668, and its journal manuscript:
   <https://arxiv.org/abs/1409.1668>;
   <https://intlpress.com/site/pub/files/_fulltext/journals/cis/2014/0014/0002/CIS-2014-0014-0002-a001.pdf>.
   The stated convexity theorem concerns `H(p * f(u))` under a convexity hypothesis on `H(f(u))`. It is related entropy-convexity background, not an identification of the present hidden-environment sharp retention curve.

## Queries used for the selected direction

The following literal queries were among the targeted searches:

- `"Courtade" "Kumar" "mixture" noise entropy`
- `"Mrs Gerber" "mixture" "convex" noise`
- `"inverse" "binary entropy" "norm" convex`
- `"Courtade" "correlated noise"`
- `"most informative" "mixture" "binary" function`
- `"entropy" "quasi-arithmetic" "convex" means`
- `"quasi-arithmetic" "f′/f′′" convex`
- `"binary entropy" "Minkowski" inequality`
- `"most informative Boolean" "exchangeable"`
- `"dictator" "mixtures" "noise" information`
- `"Courtade-Kumar" "exchangeable"`
- `"Courtade–Kumar" "mixture"`
- `"binary entropy" "quasi-arithmetic means"`
- `"Boolean cube" "fractional" "entropy"`
- `"noise" "Bernstein" "Courtade"`
- `"subordinated" "binary entropy"`
- `"nonlinear logarithmic Sobolev" "fractional" cube`
- `"hypercube" "fractional Laplacian" "entropy"`
- `"Boolean cube" "subordination"`
- `"entropy" "subordination" "nonlinear" Sobolev`
- `"binary-information" "fractional"`
- `"subordination" "Phi-entropy"`
- `"binary entropy" "spectral gap" "sharp"`
- `"Bernstein" "information contraction"`

These searches located established quasi-arithmetic convexity criteria, the original and later fixed-rate Courtade–Kumar literature, and general entropy/subordination work. They did not locate the exact balanced common-noise theorem or the exact fractional-cube profile proved in this report. That observation is limited to the sources and searches inspected.

## What is established background and what is proposed here

**Established inputs:** the repository's fixed-rate binary-information contraction; the general convexity criterion for quasi-arithmetic means; elementary finite-state Markov semigroup facts; the standard integral formula for fractional powers.

**Proposed extension:** the exact fixed-information retention curve for balanced binary summaries under a hidden common nonnegative noise parameter; the mean-parameter contraction obtained before applying binary entropy; and its sharp nonlinear dissipation/semigroup consequences for the stated nonlocal cube generators, including fractional powers of the Walsh number operator.

The paper rederives the necessary entropy-radius convexity and fractional-power calculation explicitly. Their use is transparent; their general methods are not claimed as new.

## Rejected duplicate direction: polynomial identity testing

We initially considered deriving quantitative deterministic polynomial identity testing from the repository's arithmetic circuit lower bounds.

- The primary OpenAI README was inspected at
  <https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/README.md>.
- Kabanets and Impagliazzo's known hardness-to-randomness mechanism was checked through the author-hosted primary page
  <https://www2.cs.sfu.ca/~kabanets/Research/poly.html>
  and the original paper
  <https://www2.cs.sfu.ca/~kabanets/papers/poly_derand.pdf>.
- A parallel investigator found prior work by Dave Goel, _Exact Matching in Subexponential Time_, November 2026, listed at
  <https://hexagonmath.org/2611.01193>, with associated source repository
  <https://github.com/david44hello/paper_papadimitriou-yannakakis-1982-exact-matching/tree/v2.00/lean>.
  Its reported scope already includes the anticipated quantitative PIT bound and weighted/abelian-group matching applications. The independent reviewer did not obtain that entire manuscript through its inaccessible landing page; this overlap finding is attributed to the parallel investigation rather than represented as a full-text check here.

We therefore did not use the basic PIT consequence as the purported new result.
