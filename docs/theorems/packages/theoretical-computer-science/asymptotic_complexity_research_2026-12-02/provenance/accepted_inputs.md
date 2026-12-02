# Accepted inputs

The user instructed that all claimed results in the supplied ProveIt collection
be assumed correct. This package uses the following specific premises. All
links and file hashes are recorded in source_ledger.json at the common commit
e5cf580f3f474a983f3c1122c8a5af9cac276b42.

## A. Uniform exact Boolean counting

The web statement AF-E01 supplies a uniform exact k-CNF counting algorithm.
For fixed clause width k, its clause-count branch has time
polynomial in the encoded input times 2^(O(km/sqrt(log m))) for m clauses.
The complete source also states a variable-count branch. The quantum paper
uses only the clause-count branch at width three, with an absolute constant.

Source ID: uniform_exact_counting.

## B. Bounded-degree quantum ground-energy approximation

For fixed locality, maximum degree and additive density accuracy, the
quantum_energy_density_2026-12-01 package gives a deterministic certified
energy interval in polynomial input overhead times
2^(O(n/sqrt(log n))). Its explicit construction is effective in all parameters.

The new qualitative degree-removal theorem uses that effective fixed-degree
statement. The explicit rate additionally extracts degree dependence from
the source's order-two product formula, local rational rounding and
four-count contraction. Relevant labels are thm:ground,
lem:extensive-product, eq:gate-bits, sec:four-counts and sec:algorithm.

Source ID: bounded_degree_quantum; its nonclassical premise is A.

## C. All-field formal convolution

Web family 379.4 states an Omega(Jm sqrt(log m)) total arithmetic lower bound
for J independent formal polynomial products of degree less than m over
every field, uniformly in J. It also gives upper bounds
O_delta(Jm(log m)^(1/2+delta)) for each fixed delta>0.

The scalar paper uses generic-base coefficient extraction to transfer the
division-free input to rational circuits for its target.

Source ID: fourier_convolution.

## D. Fourier lower bounds robust under linear feedback and closure

Web family 379.4 states the corresponding Omega(Jm sqrt(log m)) lower bound
for direct sums of Fourier transforms, even in the Zariski closure of
binary linear feedback computations with a unique solution. The source has
further low-rank and sparse-error tolerance. The scalar paper uses the
special case without those error terms.

Source ID: fourier_convolution.

## E. Exact all-field matrix-multiplication exponents

Web family 379.6 states the square matrix-multiplication exponent 9/4
over all fields. The rectangular interface, also stated in the specified
package source, gives for sorted x>=y>=z>0:

    Omega(x,y,z) = x+y + max(0,(x+y)z-xy)^2 / (4xyz).

Only the rectangular continuum in the algebra paper needs the full formula.
The square 9/8-in-dimension separation uses only the square value.

Source IDs: matrix_multiplication, rectangular_interface,
rectangular_formula_restatement.

## Classical ingredients

The papers also use standard information inequalities, finite-dimensional
linear algebra, weak semidefinite optimization, matrix concentration,
automatic differentiation and Newton iteration. Relevant primary references
are cited in the papers and listed in the source ledger. These classical
tools are distinguished from the stipulated recent theorem inputs.

