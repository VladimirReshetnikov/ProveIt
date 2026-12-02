# The computability hierarchy of gapped ground-state topology

Research package, December 1, 2026.

## Main result

Assuming the single-fold Diophantine representation theorem in OpenAI family 242, one degree-at-most-five polynomial Hamiltonian template on a fixed number of bosonic modes and five internal levels realizes every limit-computable binary function as the first Chern number of the ground-state line over a two-torus. Every promised instance has compact resolvent, finite heat trace at every positive inverse temperature, unique ground state, exact gap 1 at every parameter, and parameter-derivative norms at most 1. Its finite-time dynamics and resolvent remain strongly computable.

There is a matching converse for effective occupation-diagonal matrix-block families with a known positive gap and a common block Lipschitz bound: their binary Chern labels are exactly the limit-computable sets; a computable lower bound on the ground energy restricts the realizable sets to omega-c.e. sets, and constant upper and lower bounds restrict them to the union of finite n-c.e. levels. An interval of width less than the supplied gap containing the ground energy at one reference point restores decidability. A halting-complete example has all ground energies in [-7,0], exact gap 1, and no computable uniform occupation cutoff. The Chern label is stable under norm-continuous perturbations of norm less than 1/2 (gap remains positive but need not remain exactly 1).

## Files

- `chern_computability.tex` — self-contained LaTeX paper, including proofs and bibliography.
- `chern_computability.pdf` — compiled, 10-page manuscript.
- `code/verify.py` — generic quadratic circuit compiler, exact algebraic and spectral checks, and a numerical Chern integral sanity check.
- `code/verification.json` — recorded passing test output.
- `source_manifest.json` — exact catalog blobs examined and external references.
- `proof_audit.md` — scope and checks of the proof, including limits on novelty.
- `SHA256SUMS` — integrity hashes for the package files.

## Build and checks

From this directory:

```sh
pdflatex -interaction=nonstopmode -halt-on-error chern_computability.tex
pdflatex -interaction=nonstopmode -halt-on-error chern_computability.tex
pdflatex -interaction=nonstopmode -halt-on-error chern_computability.tex
python3 -m pip install sympy numpy
python3 code/verify.py
sha256sum -c SHA256SUMS
```

The tests are decidable toy examples, not a numerical implementation of an undecidable oracle. The accepted source theorem does not supply expanded coefficients of the universal polynomial or its numerical mode count. The generic compiler is effective once a polynomial is supplied. No Lean build or formal verification of the new proof was performed. The research note is conditional on the accepted source theorem, not on conjectures about the numerical experiments. Neither spatial locality nor finite-dimensional many-body topological order is claimed. The topological invariant is that of a ground-state line over external torus parameters. No repository was modified.
