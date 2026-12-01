SUBEXPONENTIAL APPROXIMATION OF QUANTUM ENERGY DENSITY
Prepared for Vladimir Reshetnikov, 1 December 2026
===================================================

Start with quantum_energy_density.pdf. Its complete LaTeX source is
quantum_energy_density.tex; the only external illustration is included in
figures/higher_order_scaling.pdf.

MAIN RESULT
-----------
Accepting the exact #3SAT theorem in anthropics/formal-math, we prove a
deterministic classical algorithm for arbitrary bounded-degree, fixed-locality
qubit Hamiltonians with rational Hermitian terms of norm at most one.
For every fixed 0 < a < 1/2, it encloses the ground energy in an interval of
width n/(log(2+n))^a in time poly(input bit length) * 2^{o(n)}.

The interaction graph is arbitrary. Terms may be noncommuting and have
complex entries. The algorithm also returns a rational tensor description
of a positive normalized density operator whose exact energy is the upper
endpoint of the interval. This is a classical tensor description, not an
efficient physical preparation procedure.

For fixed product order 2p and error epsilon*n, put
  S = O(n * epsilon^(-1-1/(2p)) * (1+log(1/epsilon))).
The time is polynomial in input length and S, times
  2^{O(S/sqrt(log(2+S)))}.
Constants depend on the fixed locality, degree, and product order.

At any fixed positive rational inverse temperature, free-energy density
can be estimated to error (log n)^(-a) for EVERY fixed a>0 in subexponential
time, using a sufficiently high fixed order. The result concerns additive
error in free energy/log partition function, not constant relative error
in the partition function.

PROOF CONTENT
-------------
1. Explicit second-order local imaginary-time estimate.
2. Rational symmetric compositions of every fixed even order.
3. Uniform extensive effective-Hamiltonian error O(n*tau^(2p)).
4. Common positive rational base matrices and exact powers/inverses.
5. Parsimonious reduction of complex rational tensor contraction to four
   width-three CNF model counts, including signs and arbitrary denominators.
6. Error budgets, certified energy interval, and exact variational state.
7. Full bit-complexity analysis and shrinking-error corollaries.

REPRODUCING THE FINITE CHECKS
---------------------------
Python 3.10 or later is recommended. Exact tests use the standard library:

  python3 run_checks.py --exact-only

For the matrix and plotting checks, install requirements.txt, then run:

  python3 run_checks.py

The recorded reports are in results/. The exact compiler is
code/gaussian_tensor_cnf.py. It supports Gaussian-rational tensors and
includes trace_circuit(num_qubits, gates) for local circuit matrices.
The example four DIMACS files and reconstruction manifest are in
examples/dimacs_demo/. Their counts (4,2,2,0), with denominator 8,
give contraction (1+i)/4.

The exact compiler tests compare independent DPLL counts, direct rational
tensor contraction, and exhaustive free-input extension. There are 24 test
cases. Formal noncommutative word checks verify 165 coefficients through
orders 2, 4, and 6. Matrix sanity checks use noncommuting complex systems
with two through six qubits. Fourth-order checks additionally verify local
rational inverses and positivity certificates exactly.

BUILDING THE PDF
----------------
A normal TeX Live installation can build the .tex file with pdflatex twice
or latexmk -pdf. The provided helper also handles the minimal installed
TeX Live configuration used for this deliverable:

  python3 build_pdf.py

It builds any needed format in a temporary directory, uses installed fonts,
and requires no network downloads. The final build report is in results/.

STATUS AND LIMITS
----------------
The manuscript is a complete human-readable proof relative to the accepted
counting input. No new Lean or Rocq verification is claimed, and the source
Lean build was not rerun. The bundled DPLL routine is a tiny verifier; the
subexponential #SAT engine is NOT implemented here. Numerical checks do not
prove the asymptotic theorem or constitute large-instance benchmarks.

The density error vanishes; the corresponding total energy error grows.
The result does not solve Local Hamiltonian at standard fine precision,
prove a QMA collapse, resolve quantum PCP, or provide efficient quantum
state preparation. Polynomial working space is not claimed. Constants in
the construction are large and can grow rapidly with the fixed order.

Source revisions and theorem roles are recorded in provenance/source_manifest.json.
provenance/novelty_audit.md records the targeted prior-art search. All 88
incoming archives at the inspected ProveIt revision were included in the
overlap screen; their file identities are in provenance/incoming_inventory.json.
The complete theorem appears to be a new consequence in the reviewed sources.
Worldwide priority and field-level breakthrough status are not certified.

The theorem was developed with AI assistance. The source counting transfer,
sparse-circuit consequences, and general product-formula techniques receive
explicit attribution in the manuscript. Unfinished research leads are excluded.
