# Source and claim audit

The ProveIt theorem catalog and selected package/web entries were inspected via the GitHub connector. The paper cites these sources with direct links.

| Source | Use |
| --- | --- |
| `docs/theorems/packages/theoretical-computer-science/circuits-query-complexity-and-learning/spectral_population_recovery_2026-12-02/paper.tex` | Baseline spectral-trace result and comparison. The new proof does not require its lower bound. |
| `docs/theorems/packages/theoretical-computer-science/circuits-query-complexity-and-learning/binary_information_channels_2026-12-03/paper.tex` | Motivation for dependent reliability experiments. Not a premise. |
| `docs/theorems/web/openai/theoretical-computer-science/119-the-courtade-kumar-and-hellinger/119.1-sharp-binary-information-contraction.md` | Motivation for binary reliability and contraction. Not a premise. |
| `docs/theorems/web/openai/theoretical-computer-science/122-quantitative-trace-reconstruction/122.3-quantitative-lower-bounds-for-trace.md` | Quantitative trace lower bound, used as a premise only in the hard segmented-population proposition. Upstream commit linked in the paper. Not independently certified or rebuilt. |

The main theorem, transitive-channel theorem, product-channel gap closure, correlated-noise theorem, reliability-coupling result, erasure design theorem, and localized-direction example are proved directly. Standard mathematical tools include Gaussian tail/small-ball bounds, conditional expectation, KL/chi-square comparison, Pinsker's inequality, Parseval, and Jensen's inequality. The tests exercise finite algebraic identities and numerical inequalities, not the full theorem.

A targeted literature check located the work of Pastore–Gastpar, Chhor–Sentenac, and Polyanskiy–Suresh–Wu, cited in the manuscript. It does not establish priority or exclude an existing equivalent theorem. The novelty claim is a proposed advance over the supplied baseline, not a guarantee of worldwide originality. The comparison with the prior paper is restricted to its stated high-accuracy regime and local or symmetric global populations, as applicable. The coupling optimization is exact for the spectral parameter, not for the exact integer minimax sample count. All asymptotic-order constants are uniform as specified; no sharp leading constant is claimed.
