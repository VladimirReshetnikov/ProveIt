# Exact polynomial compiler and toy checks

This directory implements the algebraic compiler used in the accompanying paper. It requires Python 3.10 or newer and only the standard library.

**There is no numerical universal single-fold polynomial in this directory.** The supplied examples are elementary, decidable toys. The compiler accepts an integer polynomial supplied by the caller; it does not decide or verify single-foldness, universality, or undecidability. The mathematical theorem uses the assumed existence of a fixed single-fold polynomial from the source repository.

## Reproduce the checks

From this directory:

```bash
python3 validate.py --write-artifacts
python3 compile_hamiltonian.py check artifacts/squares_compiled.json
python3 compile_hamiltonian.py complete artifacts/squares_compiled.json '{"input_index":289,"x":17}'
```

The first command emits exact JSON artifacts and a validation report. Its checks cover the low-occupation branch classification, uniqueness of circuit completion, preservation of every tested source witness, deliberate multiple-witness examples, constant gating, symbolic degree and positive-term support, artifact corruption, and a rigorous rational interval for a toy partition function. These are finite implementation checks; they are not a substitute for the proof in the paper.

## Input format

```json
{
  "description": "TOY ONLY: input_index = x^2",
  "variables": ["input_index", "x"],
  "terms": [
    {"coefficient": 1, "powers": [1, 0]},
    {"coefficient": -1, "powers": [0, 2]}
  ]
}
```

The first variable must be `input_index`; the remaining variables are nonnegative-integer witnesses. Coefficients are integers and powers are nonnegative integers. Duplicate monomials are combined. `selector` and names beginning with `wire_` are reserved.

To compile another file:

```bash
python3 compile_hamiltonian.py compile examples/cubes.json artifacts/cubes_compiled.json
```

The polynomial is split into positive and negative parts. Both are evaluated by a shared directed acyclic circuit of nonnegative constants, additions and multiplications. Each gate introduces one nonnegative variable with a quadratic constraint. Once the original variables are assigned, every intermediate variable has exactly one value. Equality of the circuit outputs is equivalent to the supplied polynomial being zero.

## Hamiltonian and exact certificate

For selector `b`, input index `e`, and all witness and circuit variables `z`, the compiler constructs

```text
qhat_j(b,e,z) = q_j(e,z) - q_j(0,0) + b*q_j(0,0)
D = [b(b-1)]^2 + sum_j qhat_j^2 + sum_{n != b} [(1-b)n]^2
T = b + e + sum(z)
H = b + e + (1+T)D.
```

The output contains the gate list, each exact quadratic constraint, expanded integer sparse polynomials for `D` and `H`, a source hash, and structural certificate data. Expansion is exact; no floating-point algebra is used.

The degree of `H` is at most five in the commuting number operators (at most ten in creation and annihilation operators). Its decomposition into nonnegative terms is

```text
H = b + e + sum_c c^2 + sum_n sum_c n*c^2.
```

Each constraint `c` involves at most three modes, so every positive term involves at most four. The positive terms are squares or a nonnegative number operator times a square; individual monomials of the expanded polynomial can have negative coefficients.

The compiler preserves multiple original witnesses. The `multiple_witnesses` example intentionally illustrates that it does not turn a general Diophantine relation into a single-fold relation.

## Toy thermal certificate

`artifacts/toy_thermal_certificate.json` gives an exact rational interval for the square-index example at `q=exp(-beta)=1/8`. It uses two separate estimates:

1. Regular states with `D>0` satisfy `H>=1+T`, giving a computable radial tail.
2. Exceptional toy states have energy `x^2+1`, giving a computable geometric upper bound on the remaining square-index series.

The calculation caps the energies summed exactly inside its finite occupation box. Every omitted term in that box is separately bounded, preventing huge unnecessary rational denominators. The JSON records all omitted-term bounds. This toy has a computable exceptional set; the universal theorem has a noncomputable exceptional set, which is precisely the difference.

## Files

- `compile_hamiltonian.py`: generic exact compiler, artifact checker, circuit completion CLI.
- `validate.py`: independent branch-semantic checks and certified toy thermal calculation.
- `examples/`: explicitly labeled nonuniversal sparse input polynomials.
- `artifacts/`: exact compiled examples, validation report, and rational toy thermal certificate.

No Lean verification is claimed.
