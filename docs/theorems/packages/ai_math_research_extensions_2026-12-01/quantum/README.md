# Superlinear quantum gate lower bounds

`quantum_lower_bounds.tex` contains the complete human-readable proof.

## Main statement

Taking the clause-sensitive counting theorem in Anthropic's `formal-math`
repository as an accepted input, there is one language `F` in `E^NP` such
that, for every fixed finite bounded-arity gate set with algebraic entries,
some positive constant `c_G` gives

`QSize_G^(2^-N)(F_N) > c_G N sqrt(log_2 N)`

for infinitely many input lengths `N`. Here error is bounded pointwise on
every input. Exact computation is a special case. Additional qubits start
in zero; depth, connectivity, and output garbage are unrestricted.

The manuscript proves the reduction, including a rounding gap valid for
arbitrary guessed quantum circuits and exact arithmetic for finite algebraic
gate sets. It does not claim the constant-error quantum case or a compiled
Lean proof. Historical novelty remains provisional.

## Reproduce the finite checks

Run from this directory:

```sh
python3 code/verify_quantum_reductions.py --output code/verification_results.json
```

The program uses only the Python standard library and exact rational
coefficients in `Q[zeta]/(zeta^4+1)`. It compares an independent state-vector
evaluator with phase-path-pair counts and checks coherent disagreement and
local-constraint test circuits, plus the rounding and union bounds on tiny
CNFs. The recorded run passed 360 checks with seed `20261201`.

These are checks of finite reduction identities. The program does not
implement the repository's asymptotic #SAT algorithm and is not a formal
verification of the full theorem.

## Build the PDF

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error quantum_lower_bounds.tex
```

The paper uses standard LaTeX packages and embeds its bibliography. No
external bibliography database or network access is required to compile it.

## Primary input

- Repository: <https://github.com/anthropics/formal-math>
- Commit: `487d55985d80f85f6b749248c513ec43eae38336`
- Statement: `eth/MainResults.lean`, `MainResults.MainTheorem`
- Used bound: exact #3SAT counting in `2^O(m/sqrt(log m))` time, with `m`
  clauses, after count-preserving normalization.

Williams's algorithmic lower-bound method and prior sparse quantum
simulation papers are cited in the manuscript. The exact quantum
lower-bound extension is distinguished from those inputs.
