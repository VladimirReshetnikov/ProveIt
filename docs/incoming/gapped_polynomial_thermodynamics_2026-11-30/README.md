# A gapped polynomial Hamiltonian with noncomputable thermal equilibrium

Prepared for Vladimir Reshetnikov — November 30, 2026.

## Main result

Accepting the single-fold Diophantine representation theorem in OpenAI's
math repository, the paper proves the existence of one fixed Hamiltonian
that is an integer sum-of-squares polynomial of degree at most six in a
fixed finite number of bosonic number operators and has:

- The known vacuum as its unique ground state, with energy zero.
- A known unique first excited state at energy one; every other state has
  energy at least four.
- Compact resolvent and a finite partition function at every positive
  inverse temperature.
- A partition function of Turing degree exactly the halting problem at
  every positive computable inverse temperature.
- Computable finite-time dynamics and a strongly computable unnormalized
  heat operator, but a noncomputable normalized thermal state.

The paper also proves:

1. A single polynomial family with a fixed mode count realizes every
   computably enumerable Turing degree at every computable positive
   temperature.
2. An arbitrarily long square-ladder prefix of the spectrum can be known
   in advance without removing the thermal obstruction.
3. The halting-complete result survives every bounded computable
   self-adjoint perturbation with a supplied computable norm bound.
   An explicit bounded noncommuting perturbation preserves the known
   ground state and exact unit gap.

## Start here

- paper/noncomputable_equilibrium.pdf — complete mathematical paper.
- paper/noncomputable_equilibrium.tex — complete LaTeX source, including
  its bibliography, proofs, source assumptions, and formalization plan.
- code/README.md — executable compiler and exact verification guide.
- code/verification/verification_report.json — results of the executed
  checks, including exact spectra of two illustrative models.
- provenance/source_manifest.json — pinned source references and hashes.
- provenance/proof_review.md — mathematical review and claim boundaries.
- SHA256SUMS — checksums of the final package contents.

## Exact construction

Let Q(z) be the sum of squares of activated quadratic arithmetic-circuit
constraints for a universal single-fold Diophantine representation. The
tuple z includes a selector s, a program index a, all witnesses, and
all arithmetic wires. Its only natural-number zeros are the vacuum and
one active witness for each halting index.

The Hamiltonian is

    h(z,r) = 2 (1 + sum_i z_i^2) Q(z) + (a + 2s)^2 + r^2.

The auxiliary coordinate r gives the known vacuum ladder. The factor
1 + sum_i z_i^2 forces every constraint-violating state to high energy
as its occupation grows. Valid halting witnesses can have enormous
occupation labels but known energy (a+2)^2, which makes a computable
thermal cutoff impossible.

## Reproduce the code checks

Python 3.10 or later is sufficient for the compiler and integer checks.
SymPy is required for the symbolic degree and SOS-identity check.

    cd code
    python3 run_checks.py

The delivered run used Python 3.12.14 and SymPy 1.14.0. All eight tests
passed with no skipped tests. Running the command regenerates the
verification JSON and example formulas.

## Build the paper

On a configured TeX Live or MiKTeX installation:

    cd paper
    latexmk -pdf -interaction=nonstopmode -halt-on-error noncomputable_equilibrium.tex

No external figures or bibliography database are needed. The document
uses standard LaTeX packages: lmodern, microtype, geometry, amsmath,
amssymb, amsthm, mathtools, bm, booktabs, array, longtable, enumitem,
xcolor, hyperref, fancyhdr, and listings.

## Mathematical and implementation scope

The source theorem is Theorem 1.1 of *Single-fold Diophantine
representations*, OpenAI family 242, at commit
3344da59991ed94f9ba711217b29c1d760badfa6.

That source leaves certain fixed arithmetic constants unspecified.
Accordingly, this archive does **not** supply an expanded numerical
universal polynomial or a concrete universal mode count. The generic
compiler is executable once an explicit representing polynomial is
supplied. The included examples P(a,x)=x-a and P(a,x)=x^2-a are
decidable toy models and are not presented as universal instances.

The new proof has been checked through independent mathematical review
within this research session and exact implementation checks. It is not
a Lean-verified proof, and the upstream Lean project was not rebuilt.
The paper specifies the interfaces for a future formalization.

The number of modes is finite but the Hilbert space is infinite:
occupations are unbounded. Degree six refers to the number operators,
not the creation/annihilation operators. The main Hamiltonian is
diagonal; the perturbation extension adds a bounded term that need not
have a polynomial description. No claim of a physical hypercomputer
or of real-variable coercivity is made.

## Novelty boundary

Diophantine Hamiltonian encodings, undecidable ground-energy questions,
and noncomputable partition functions have important predecessors,
including Kieu, Smith, Baez–Stay, and Lin–McCarthy. The proposed new
contribution is the precise conjunction of polynomial normal form,
fixed finitely many modes, known vacuum and exact gap, compact
resolvent, all-temperature finiteness, exact degree realization, and
the robustness results proved here. The targeted literature search did
not establish global priority.

All requested work is provided in this archive. No repository was
modified and nothing was published.
