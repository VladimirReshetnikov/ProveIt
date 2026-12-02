# The latency exponent of exact convolution

Research note, 2 December 2026. **Conditional on the two Fourier-circuit results imported from ProveIt web catalog item 379.4**, as requested. The new mathematical arguments are in `paper.tex` and `paper.pdf`.

## Result

For any fixed transcendental a in (0,1), including a = 1/e, consider the causal convolution with h[j] = a^(j^2), or its inverse causal Toeplitz filter. Let J independent length-n streams arrive simultaneously, one coefficient per stream per time step. Each output at t is due by min(t+d,n-1), 0 <= d < n. In exact binary weighted linear-gate complexity over R or C, allowing arbitrary constants and sharing between streams, the optimal cost is

    J*n*(sqrt(1+log2(n)) + 1+log2(n/(d+1))) * (1+log2(n))^o(1).

The exponent error is uniform in d and J. The paper proves explicit uniform lower and upper bounds, a more precise upper bound with a log-log factor in the online part, a robust feedback/border obstruction for the Gaussian cross block, and a transfer to the inverse and regular exact arithmetic circuits. The upper bound applies to all fixed kernels; the lower bound concerns this particular fixed kernel family. All precomputed scalar coefficients and unrestricted storage are allowed.

## Contents

- `paper.pdf`: compiled mathematical research note; definitions, theorems, proofs, limitations, bibliography and further questions.
- `paper.tex`: standalone editable LaTeX source.
- `code/verify.py`: exact modular reference checks of the chirp identity, ranks, inverse identity, block convolution, recursive online and delayed schedules.
- `verification/results.json`: actual output of the verification script.
- `verification/proof_audit.md`: proof-obligation and limitation checklist.
- `source_manifest.json`: inspected catalog sources, blob hashes where returned, exact dependency labels, and prior art.
- `Makefile`: rebuild and verification commands.

## Reproduction

Python 3.10+ (standard library only) and a conventional pdfLaTeX distribution with amsmath, amsthm, lmodern, microtype and hyperref suffice. No network is needed to run the checks or compile the paper.

    make verify
    make pdf

The code intentionally uses naive modular DFTs and a balanced small recursive split; it is not an implementation or benchmark of the imported fast circuits. Finite modular checks do not establish the asymptotic bounds or the transcendental specialization. Those are proved in the manuscript.

## Scope and originality

No source repository was modified. The theorem collection root index, `web/` index, Hexagon complexity catalog, OpenAI theoretical-computer-science index, full item 379.4 statement file, and selected related local package READMEs were inspected. This was a targeted rather than exhaustive survey. The only substantive accepted recent premises are the Fourier upper bound and robust lower bound. The new proof has not been formally verified or independently refereed; worldwide priority is not established. The result is nonuniform exact arithmetic-gate complexity, not bit time, bounded-precision approximation, or numerical stability, and no claim is made about unrestricted branching algorithms.
