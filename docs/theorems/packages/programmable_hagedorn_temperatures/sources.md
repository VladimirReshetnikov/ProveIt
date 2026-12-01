# Source and proof dependency ledger

## Repository material actually inspected

GitHub connector read-only access; branch `main`, December 1, 2026.

- [Theorem index](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/README.md) (129 packages reported by index).
- [Full result index](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/RESULTS.md): searched for Hagedorn, critical inverse temperature, abscissa, spectral multiplicities, prescribed spectrum, computable multiplicities. No exact Hagedorn or critical inverse temperature hit. This is not a full semantic duplicate audit.
- [Web catalog](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/web), vendor and OpenAI family indices, mathematical logic index, family 004 synopsis, family 242 synopsis and full theorem statement, AxiomMath ERH statements. The mathematical dependency is OpenAI family 242 only; neither AxiomMath nor Anthropic is needed by this proof.
- [Family 242.1 statement](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/mathematical-logic/242-single-fold-diophantine-representations/242.1-single-fold-diophantine-representations.md), sourced from [OpenAI pinned revision 3344da59991ed94f9ba711217b29c1d760badfa6, main.tex lines 56–64](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Single-fold-Diophantine-representations-September-24-2026/build/main.tex#L56-L64). This is the sole recent theorem assumed, not independently rebuilt. The source explicitly leaves certain fixed constants unspecified.
- Read the README summaries of `noncomputable_thermal_equilibrium`, `gapped_polynomial_thermodynamics_2026-11-30`, `polynomial_gibbs_trace_2026-11-30`, and `turing_complete_bosonic_thermodynamics_2026-11-30`; read the first package's main TeX file. Reused and credited the quadratic gate and violation penalty construction; the new ingredient is computable arbitrary multiplicities and programming their convergence instead of their individual noncomputability.
- Other candidate packages screened: effective fields, simple groups, projection dimensions, smooth geometry. This was a selective research survey, not a complete proof audit of every package or every vendor statement.

## Classical antecedents and external literature

- Becher, Bugeaud, Slaman, *The irrationality exponents of computable numbers*, Proc. AMS 144 (2016), 1509–1521, [DOI](https://doi.org/10.1090/proc/12841), Lemma 4 gives the effective limsup equivalence. We include a direct proof rather than claim the equivalence new.
- Baez and Stay, *Algorithmic thermodynamics*, MSCS 22 (2012), 771–787, [DOI](https://doi.org/10.1017/S0960129511000521): uncomputable boundary partition functions in algorithmic thermodynamics.
- Bausch, Cubitt, Watson, *Uncomputability of phase diagrams*, Nat. Commun. 12 (2021), 452, [DOI](https://doi.org/10.1038/s41467-020-20504-6).
- Cubitt, Perez-Garcia, Wolf, *Undecidability of the spectral gap*, Nature 528 (2015), 207–211, [DOI](https://doi.org/10.1038/nature16059).

The root test, the Turing-degree coding by separated digits, and the standard arithmetical hierarchy are classical. The FIN completeness argument is given in full. The effective limsup classification is also proved directly. The restricted spectral realization, resulting exact classification, and boundary moment criterion are the new deductions developed here. Targeted web search did not establish global novelty; it is not a claim of first discovery in the entire literature.
