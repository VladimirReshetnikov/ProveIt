# Sources and dependency audit

## Repository inspected through GitHub

- https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems — directory listing and README, README blob `ebc6898025d9c5460a606c5aac0a3a775f322c18`.
- https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/web — directory listing and README, README blob `7c6887e3d6f9ab18c41c51a935a7d66ac425dd01`. The OpenAI theoretical-computer-science index, Anthropic arithmetic lower bounds statements, and AxiomMath vendor README were also inspected during selection. This was a targeted survey rather than a complete rereading of thousands of catalog entries.
- https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/number-theory/power_frequency_gaps_2026-12-02/paper.tex — complete LaTeX source, blob `83978414e67ff7f2108c823966cc6a3734c8f332`. Main upper constant, imported lower bound, measure families, perturbation idea, and numerical LP remarks. Also read its README and entire `verification/verify.py`.
- Other candidate package READMEs inspected: `exact_degree_statistical_information`, `binary_kernel_complexity`, `projective_signrank_2026-12-02`, and `dynamic_pseudoinverse_results_2026-12-02`.

## External context

Gady Kozma and Ferenc Oravecz, On the gaps between zeros of trigonometric polynomials, Real Analysis Exchange 28(2), 447–454. Bibliographic record confirmed by a limited public search, including https://weizmann.elsevierpure.com/en/publications/on-the-gaps-between-zeros-of-trigonometric-polynomials/ and https://arxiv.org/abs/math/0601021. The older lower/upper constants are taken from the ProveIt paper's account of the GRH article; that article was not independently reread for this note.

## Dependency distinctions

- Upper bound: self-contained analytic proof and rational certificate. No RH, algebraic-complexity conjecture, or numerical solver correctness is needed.
- Original square-frequency lower bound and previous upper constants: accepted as requested, used only for comparison.
- Novelty relative to the selected ProveIt manuscript: it proposed a discretized three-point LP without a rigorous certificate. This note supplies a rigorous lifting argument, exact covering certificate, and tail bound. Worldwide priority is not certified; the search was limited.
- No independent peer review or Lean formalization. No useful explicit finite-N threshold is supplied.
