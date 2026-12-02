# Sources, provenance, and comparison

## Repository snapshots

The GitHub connector was used to inspect the requested directories, including the web subdirectory. The main refs returned these revisions on 1 December 2026:

- ProveIt: `b95cab0fbf993a8ae59463d02f8ea50924d8be54`
- OpenAI math: `3344da59991ed94f9ba711217b29c1d760badfa6`

### Primary theorem (imported)

OpenAI, *Euclidean geometry in the asymptotic spectrum of tensors*, November 24, 2026 edition.

- [Manuscript directory](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026)
- [Introduction LaTeX and Theorem 1.1](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/intro.tex) (retrieved blob `badaa033ae1b8c48848922d57a6ac5d4e6aaebac`)
- [Manuscript README](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/README.md) (retrieved blob `be4db1541e858fefe0545a95d303a6dbf0e10ec0`)

Theorem 1.1 supplies compatible Euclidean tensor prices. At a finite set of sites of positive diameter, a price is normalized mean width times the logarithm of an additive, multiplicative, restriction-monotone spectral point. The wire price is the Euclidean distance multiplied by log alphabet size. The shared diagonal on all sites has price equal to width times log alphabet size. These are the only non-elementary inputs to the new spectral statements. We do not import the companion matrix-multiplication exponent claim, the full CAT(0) extension theorem, or a characterization of arbitrary spectral points. The supplied existence theorem is assumed, not independently verified.

### ProveIt and the web subcatalog

- [Theorems index](https://github.com/VladimirReshetnikov/ProveIt/blob/b95cab0fbf993a8ae59463d02f8ea50924d8be54/docs/theorems/README.md) (retrieved blob `5adde6aaa55d6ae7cf967aa9f9a114ace4a0f7b0`). The package-title inventory was scanned to identify the closest relevant work.
- [Web catalog README](https://github.com/VladimirReshetnikov/ProveIt/blob/b95cab0fbf993a8ae59463d02f8ea50924d8be54/docs/theorems/web/README.md) (retrieved blob `985b403abcdc6749a166aefe6a974b19fb85d911`). It describes the OpenAI, Anthropic, and AxiomMath collections and their pinned sources. The OpenAI vendor index was inspected for the tensor-related families.
- [OpenAI family 379](https://github.com/VladimirReshetnikov/ProveIt/tree/b95cab0fbf993a8ae59463d02f8ea50924d8be54/docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its) (family README blob `92b6cf9ab0e5bd915d630024d9efd9eb649a71a1`). Its manuscript list, theorem statements in 379.1 (blob `f6a58c284d1bd7de5a938ce2659547c8286bfc15`), and the related matrix-multiplication statement in 379.6 (blob `03bd503e376165221cec01f6d41f6672a0232268`) were examined. The other family titles and the nearby family 107 directory were inspected for context, not used as proof inputs.

### Closest ProveIt packages

1. [tensor_spectrum_conversion_gap](https://github.com/VladimirReshetnikov/ProveIt/tree/b95cab0fbf993a8ae59463d02f8ea50924d8be54/docs/theorems/packages/tensor_spectrum_conversion_gap), *An unbounded gap beyond non-crossing tensor spectra*, LaTeX blob `4fa923a12219e3c96ad3ae2eeb9134067c38b5b1`.

   Its main theorem gives exact tripartite coarsenings, simultaneous compatible-cut saturation, a fine product-grid geometric obstruction, and parallel routing. Its continuous quantile transport followed by rounding produces the error `sqrt(d)/k`. We reuse and credit its compatible-cut saturation and parallel reversal ideas, giving self-contained arguments. The new construction instead matches all target color-pair counts for arbitrary r, derives a discrete entropy-dependent lattice term, proves a sharp converse with block-sign partitions, and establishes the growing-r, finite-alphabet, and switch-entropy theorems. In particular the earlier fixed-r fine-grid gap is a special scale, not a new result claimed here.

2. [cubical_tensor_conversion](https://github.com/VladimirReshetnikov/ProveIt/tree/b95cab0fbf993a8ae59463d02f8ea50924d8be54/docs/theorems/packages/cubical_tensor_conversion), *The square-root law for switched tensor networks*, LaTeX blob `86297624e155fec514de97fcc14d44450ac029f9`.

   The earlier result proves exact leading rates and entropy corrections for a direct sum of individual edge wires and translation-invariant product demands on a cube. This paper addresses a different matching-switch model and gives a converse over all matching families that pass low-order coarsenings. It does not repeat the exact cubical rate formula.

## Novelty and literature search

A targeted public-web search for tensor spectra, grouping/coarsening, graph tensors, and discrete entropy/Wasserstein transport was performed. It located related tensor-spectrum literature, including Vrana and Zuiddam's November 25 preprint *The asymptotic spectrum of tensors is connected* (https://arxiv.org/abs/2611.34664), but did not establish a previous theorem giving this phase diagram or branch-counting hierarchy. The search was not an exhaustive review; novelty is a candidate research claim relative to the inspected results, not certified publication priority. No claims depend on the search results themselves.

## Dependency audit

- Unconditional: discrete quantile transport, equal-subset matching, exact quotient lift, compatible-cut saturation, block-sign length converse for exact quotient signatures, parallel reversal and local routing, exact complementary-color branch count.
- Conditional on the supplied Euclidean-price theorem: the Euclidean spectral phase diagram (including the converse for arbitrary spectral-passing families), catalytic copy lower bounds, grouped detection threshold, and finite-alphabet counting lower bound under spectral comparison.
- No Lean formalization, no independent validation of the imported paper, and no assertion of an exact global capacity in the lattice regime.
