SUBEXPONENTIAL EXACT QUANTUM SIMULATION IN INTERACTION CYCLE RANK
Research derivation prepared for Vladimir Reshetnikov
December 1, 2026

MAIN RESULT

Accepting the Boolean tensor-contraction argument in the pinned OpenAI
source, bounded-degree tensor networks of fixed bond dimension over any
fixed number field can be contracted exactly in

    poly(L) * 2^O(beta / sqrt(log2(beta + 2)))

bit operations and polynomial workspace, for full binary input length L
and cycle rank beta = E - V + components.

For a quantum circuit, beta is the cycle rank of the interaction
MULTIGRAPH: one vertex per qubit and one separate edge for every
two-qubit gate occurrence, including repeated pairs. Exact amplitudes
and any specified marginal event have this bound. One-qubit chains
and arbitrary coefficient precision affect only a fixed polynomial
factor in the input length.

An epsilon-total-variation sampler has the same exponential factor and
worst-case polynomial workspace, with polynomial dependence on
log(1/epsilon). Positive-probability computational-basis postselection
is also supported. An optional exact fair-coin sampler has expected
polynomial workspace, not a worst-case polynomial workspace bound
when probabilities can be irrational.

FILES

paper.tex / paper.pdf
    Full theorem statements, complete extension proofs, arithmetic and
    space audit, quantum reduction, comparisons and limitations.

reference_reduction.py
    Exact integer/rational network reference: binary-digit polynomials,
    generalized CRT, denominator clearing, and constant-bond cycle-rank
    kernelization. Its contraction backend is exhaustive.

test_reference_reduction.py / reference_test_results.json
    Deterministic checks and their actual results.

quantum_reference.py
    Exact Q(zeta_8) arithmetic, statevector reference, local-chain
    compression, paired marginal networks and elementary contraction.

test_quantum.py / quantum_checks.json
    Independent exact comparisons and recorded results, including
    long local chains, large coefficients, cycles and postselection.

test_fixed_field.py / fixed_field_checks.json
    Balanced-radix conversion checks for fixed algebraic coefficients.

example_network.json
    An exact rational tensor-network example for the command-line tool.

review.txt
    Independent mathematical review of precision lifting, space,
    cycle rank, quantum topology and sampling scope.

source_manifest.json / source_audit.txt
    Exact source URLs, pinned commits, source digests and novelty scope.

Makefile
    Build and check commands.

SHA256SUMS.txt
    Integrity hashes for the delivered files, excluding the hash file.

REPRODUCTION

Python 3.10+ is sufficient; the Python code uses only the standard library.
To run the exact checks:

    python3 test_reference_reduction.py
    python3 test_quantum.py
    python3 test_fixed_field.py

To compile the paper, install pdfLaTeX with the usual AMS, Latin Modern,
geometry, microtype, hyperref, xurl, booktabs and fancyhdr packages, then:

    pdflatex -interaction=nonstopmode -halt-on-error paper.tex
    pdflatex -interaction=nonstopmode -halt-on-error paper.tex

Or use:

    make paper
    make check

VERIFICATION STATUS

The included executable code checks the finite reductions with slow,
exact backends. It does NOT implement the imported subexponential
algorithm and is NOT a benchmark for the asymptotic theorem.

The extension is a human-readable mathematical proof relative to the
accepted source argument. It is not a completed Lean formalization,
and no independent Lean build of the source is claimed.

The proposed new contribution is the simultaneous cycle-rank,
arbitrary-precision, fixed-polynomial-input-factor and polynomial-space
guarantee. Earlier sparse simulation, time-only precision repair and
matching-polynomial cycle kernels are credited. The targeted literature
comparison does not certify worldwide historical priority.

No source repository was modified.
