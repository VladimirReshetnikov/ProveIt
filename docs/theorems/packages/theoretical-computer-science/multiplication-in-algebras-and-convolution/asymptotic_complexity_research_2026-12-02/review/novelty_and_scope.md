# Novelty and scope assessment

This note distinguishes the new deductions from their accepted inputs and
from established mathematical techniques. It records a research assessment,
not a certification of worldwide priority.

## Quantum result

The inspected catalog predecessor concerns fixed maximum degree and permits
arbitrary bounded-degree interaction topology. The new paper removes the
maximum-degree assumption for sparse two-local qubit Hamiltonians at every
fixed additive density accuracy. It proves an explicit deterministic
subexponential bit-time bound and a randomized weighted dense corollary.

The proof combines a degree gap, asymmetric information rounding, a constant
mesh of hub moments with an infinity-norm penalty, small-subsystem weak SDP
optimization, and the accepted bounded-degree solver. It first establishes
uniform subexponential time through an effective race, then obtains the
explicit rate by extracting all relevant degree dependence from the source.

High/low-degree decomposition and information-theoretic product approximations
are established approaches. Brandao–Harrow and Bergamaschi are cited as
precedents. The claimed contribution is the complete transfer to the accepted
subexponential solver and its quantitative guarantees, rather than invention
of those general techniques.

The source's explicit vanishing-density-error guarantees are not inherited
for arbitrary degree. The new theorem is for fixed accuracy and two-local
qubits. No statement about quantum PCP, polynomial-time QMA algorithms,
relative ground-energy error or efficient physical state preparation is made.

## Scalar coefficient result

The imported Fourier/convolution lower bounds concern large linear or
multi-output tasks. The new paper transfers them to a single explicit cubic
coefficient, proves its characteristic trichotomy, and shows that even scalar
aggregation of independent instances retains additive complexity.

The broader threshold applies to every nonempty real open input patch and
to arbitrary fixed-arity C² primitives and regular implicit networks. Its
key steps are a free Hankel parameter family, a complex closure argument,
and a chirp specialization giving a Fourier block. These are proved
explicitly and do not assume analytic continuation of smooth primitives.

Differentiation, Hessian-vector products, interpolation and Newton iteration
have classical precedents, credited in the paper. The result counts total
scalar work; nonscalar multiplication complexity is a different measure.
The upper bounds achieve logarithmic exponent 1/2 with positive slack,
not a proved endpoint O(N sqrt(log N)) bound. For a general formal series,
only the lower threshold is claimed; matching upper bounds are justified
for the listed function families.

## Commutative algebra result

Embedding a bilinear map into a commutative algebra with radical cube zero
is an elementary construction. The triangular polynomial chart on its
normalized unit group is likewise elementary. Neither construction is
presented as a new general algebraic mechanism.

The new classification combines those constructions with the accepted exact
matrix exponents: multiplication exponent 9/8 in dimension, characteristic-
dependent inversion, a continuum of rectangular exponents, and optimal
combined chart/inverse complexity in the strictly superlinear regime.

The strongest conceptual corollary supplies two products on the identical
coordinate space with identical unary functional calculus, while the
binary arithmetic complexities differ. This property uses characteristic
two, where each individual radical element may square to zero even though
products of distinct radical elements do not.

Formal identities over finite fields are essential. No pointwise hardness
claim is made for inversion on the normalized characteristic-two unit group:
that map is the identity.

## Review status

The three derivations were reviewed for logical gaps, model mismatches and
overlap with inspected catalog packages. A separate agent checked the
quantum argument, its explicit degree dependence and the scalar closure
argument. The root review checked the new reductions and their relation
to the source statements. Review notes are included.

The archive contains human-readable proofs and reproducible finite checks.
It does not contain Lean proofs of the new theorems, a rebuild of upstream
formal developments, or implementations of the stipulated fast algorithms.
