"""Exact finite-dimensional geometry used by the ILP research prototype.

All geometric decisions use SymPy Rational arithmetic.  No floating-point
square root, numerical ellipsoid solver, or probabilistic primality test is
used.  The implementation is intentionally small and auditable; it is not a
high-performance lattice package.

The public routines are:
  normalize_columns(A, b=None)
  build_ellipsoid(A)
  enumerate_ellipsoid(A, Q, center, radius_squared, return_stats=False)
  build_local_hash(A, Q, radius_squared=None)
  avoid_hyperplanes(differences, prime)
  hash_vector(x, prime, vector)

The asymptotic guarantees in the accompanying manuscript apply after column
lattice normalization.  Integer lattice enumeration itself also works before
normalization, but its determinant parameter then need not be intrinsic.
"""

from itertools import product
from math import isqrt

import sympy as sp
from sympy.matrices.normalforms import hermite_normal_form


def _integer_matrix(A):
    A = sp.Matrix(A)
    if any(not x.is_Integer for x in A):
        raise ValueError("A must have integer entries")
    return A


def _column(vector, dimension):
    ans = sp.Matrix(vector)
    if dimension == 0 and len(ans) == 0:
        return sp.zeros(0, 1)
    if ans.shape != (dimension, 1):
        raise ValueError("wrong vector dimension")
    if any(not x.is_Rational for x in ans):
        raise ValueError("vectors and centers must have rational entries")
    return ans


def normalize_columns(A, b=None):
    """Select independent rows and express columns in their own lattice basis.

    Returns a dictionary containing A, b, basis, rank, rows, consistent,
    lattice_feasible, and original_A.  ``basis`` is the Hermite basis in the
    selected row coordinates.  Inconsistent right-hand sides are reported;
    no equation is silently dropped.  A nonintegral normalized b witnesses
    failure of column-lattice membership.
    """
    A = _integer_matrix(A)
    m, n = A.shape
    rhs = None if b is None else _column(b, m)
    if rhs is not None and any(not x.is_Integer for x in rhs):
        raise ValueError("the right-hand side must be integral")
    rows = tuple(A.T.rref()[1])
    r = len(rows)
    consistent = True if rhs is None else A.row_join(rhs).rank() == r
    if r == 0:
        return {
            "A": sp.zeros(0, n), "b": None if rhs is None else sp.zeros(0, 1),
            "basis": sp.zeros(0, 0), "rank": 0, "rows": rows,
            "consistent": bool(consistent),
            "lattice_feasible": bool(consistent), "original_A": A,
        }
    reduced = A.extract(rows, range(n))
    H = hermite_normal_form(reduced)
    if H.shape != (r, r) or H.det() == 0:
        raise ArithmeticError("Hermite form did not produce a full lattice basis")
    Hinv = H.inv()
    normalized = Hinv * reduced
    if any(not x.is_Integer for x in normalized):
        raise ArithmeticError("column-lattice normalization was not integral")
    normalized_rhs = None if rhs is None else Hinv * rhs.extract(rows, [0])
    lattice_feasible = bool(consistent) and (
        normalized_rhs is None or all(x.is_Integer for x in normalized_rhs)
    )
    return {
        "A": normalized, "b": normalized_rhs, "basis": H, "rank": r,
        "rows": rows, "consistent": bool(consistent),
        "lattice_feasible": bool(lattice_feasible), "original_A": A,
    }


def build_ellipsoid(A):
    """Construct Q with a_j^T Q a_j <= 1 by exact covariance updates.

    Q is rational positive definite.  If the columns generate Z^r and Delta
    is their largest maximal minor, sqrt(det Q) is at least
    2^(-r) sqrt(r!/r^r)/Delta.  The construction never computes Delta.
    """
    A = _integer_matrix(A)
    r, n = A.shape
    if r == 0:
        return {"Q": sp.zeros(0, 0), "M": sp.zeros(0, 0),
                "updates": 0, "determinant_ratios": [], "selected_columns": ()}
    pivots = tuple(A.rref()[1])
    if len(pivots) != r:
        raise ValueError("A must have full row rank")
    B = A.extract(range(r), pivots)
    M = (B * B.T) / r
    alpha = sp.Rational(1, 2 * r)
    ratios = []
    while True:
        inverse = M.inv()
        leverages = [(A[:, j].T * inverse * A[:, j])[0] for j in range(n)]
        j = max(range(n), key=lambda j: leverages[j])
        if leverages[j] <= 4 * r:
            break
        ratio = (1 - alpha) ** (r - 1) * (1 - alpha + alpha * leverages[j])
        if ratio <= sp.Rational(3, 2):
            raise ArithmeticError("determinant growth certificate failed")
        ratios.append(ratio)
        M = (1 - alpha) * M + alpha * A[:, j] * A[:, j].T
    Q = (4 * r * M).inv()
    if any((A[:, j].T * Q * A[:, j])[0] > 1 for j in range(n)):
        raise ArithmeticError("enclosing ellipsoid certificate failed")
    return {"Q": Q, "M": M, "updates": len(ratios),
            "determinant_ratios": ratios, "selected_columns": pivots,
            "max_leverage": max(leverages)}


def _integer_interval(center, radius_squared):
    """All integers z satisfying (z-center)^2 <= radius_squared, exactly."""
    center = sp.Rational(center)
    radius_squared = sp.Rational(radius_squared)
    if radius_squared < 0:
        return (1, 0)
    a, b = int(center.p), int(center.q)
    scaled = radius_squared * b * b
    bound = isqrt(int(scaled.p) // int(scaled.q))
    # b*z-a is integral, so replacing its radius by floor(sqrt(scaled))
    # preserves every boundary case, including perfect squares.
    lower = -((-(a - bound)) // b)
    upper = (a + bound) // b
    return lower, upper


def _q_gram_schmidt(B, Q):
    r = B.rows
    orthogonal, lengths = [], []
    mu = [[sp.S.Zero] * r for _ in range(r)]
    for i in range(r):
        raw = B[:, i]
        current = raw.copy()
        for j in range(i):
            coefficient = (raw.T * Q * orthogonal[j])[0] / lengths[j]
            mu[i][j] = coefficient
            current -= coefficient * orthogonal[j]
        length = (current.T * Q * current)[0]
        if length <= 0:
            raise ValueError("Q must be positive definite")
        orthogonal.append(current)
        lengths.append(length)
    return mu, lengths


def enumerate_ellipsoid(A, Q, center, radius_squared, return_stats=False):
    """List integer x with (x-center)^T Q (x-center) <= radius_squared.

    Uses independent-column sublattice cosets and suffix sphere enumeration.
    The matrix square root of Q is never formed.  An optional dictionary of
    node counts makes skew-basis overhead visible in finite validations.
    """
    A = _integer_matrix(A)
    Q = sp.Matrix(Q)
    r, n = A.shape
    center = _column(center, r)
    radius_squared = sp.Rational(radius_squared)
    if radius_squared < 0:
        raise ValueError("radius_squared must be nonnegative")
    if Q.shape != (r, r) or Q != Q.T or any(not x.is_Rational for x in Q):
        raise ValueError("Q must be a symmetric rational matrix of the right size")
    if r == 0:
        result = {"points": [()], "nodes_by_depth": [1], "nodes_total": 1,
                  "cosets": 1, "selected_columns": (), "basis": sp.zeros(0, 0)}
        return result if return_stats else result["points"]
    pivots = tuple(A.rref()[1])
    if len(pivots) != r:
        raise ValueError("A must have full row rank")
    B = A.extract(range(r), pivots)
    Binv = B.inv()
    H = hermite_normal_form(B)
    diagonal = [int(H[i, i]) for i in range(r)]
    if any(d <= 0 for d in diagonal):
        raise ArithmeticError("unexpected Hermite diagonal")
    mu, squared_lengths = _q_gram_schmidt(B, Q)
    nodes = [0] * (r + 1)
    points = []
    coordinate = [0] * r

    for representative in product(*(range(d) for d in diagonal)):
        rep = sp.Matrix(representative)
        target = Binv * (center - rep)
        nodes[0] += 1

        def recurse(i, remaining):
            if i < 0:
                point = rep + B * sp.Matrix(coordinate)
                points.append(tuple(int(z) for z in point))
                return
            shift = target[i] - sum(
                (mu[j][i] * (coordinate[j] - target[j]) for j in range(i + 1, r)),
                sp.S.Zero,
            )
            lower, upper = _integer_interval(shift, remaining / squared_lengths[i])
            for z in range(lower, upper + 1):
                coordinate[i] = z
                next_remaining = remaining - squared_lengths[i] * (z - shift) ** 2
                if next_remaining < 0:
                    raise ArithmeticError("exact interval computation admitted an invalid node")
                nodes[r - i] += 1
                recurse(i - 1, next_remaining)

        recurse(r - 1, radius_squared)
    points.sort()
    result = {"points": points, "nodes_by_depth": nodes, "nodes_total": sum(nodes),
              "cosets": abs(int(B.det())), "selected_columns": pivots, "basis": B}
    return result if return_stats else points


def hash_vector(x, prime, vector):
    """Evaluate the additive modular hash on an integer vector."""
    if len(x) != len(vector):
        raise ValueError("hash dimension mismatch")
    return sum(int(a) * int(b) for a, b in zip(x, vector)) % int(prime)


def avoid_hyperplanes(differences, prime):
    """Deterministically avoid fewer than prime nonzero linear constraints.

    ``prime`` must be prime.  build_local_hash certifies this with an exact
    sieve.  This helper deliberately avoids an expensive repeated primality
    check for callers that already have such a certificate.
    """
    prime = int(prime)
    differences = [tuple(int(x) % prime for x in d) for d in differences]
    if len(differences) >= prime:
        raise ValueError("need fewer constraints than field elements")
    if not differences:
        return ()
    r = len(differences[0])
    if any(len(d) != r for d in differences):
        raise ValueError("inconsistent difference-vector dimensions")
    groups = [[] for _ in range(r)]
    for d in differences:
        nonzero = [i for i, value in enumerate(d) if value]
        if not nonzero:
            raise ValueError("a forbidden vector is zero modulo the chosen prime")
        groups[nonzero[-1]].append(d)
    vector = [0] * r
    for k, group in enumerate(groups):
        forbidden = set()
        for d in group:
            partial = sum(vector[i] * d[i] for i in range(k)) % prime
            forbidden.add((-partial * pow(d[k], -1, prime)) % prime)
        candidate = 0
        while candidate in forbidden:
            candidate += 1
        if candidate >= prime:
            raise ArithmeticError("hyperplane avoidance exhausted the field")
        vector[k] = candidate
    if any(hash_vector(d, prime, vector) == 0 for d in differences):
        raise ArithmeticError("hyperplane avoidance certificate failed")
    return tuple(vector)


def first_prime_after(bound):
    """An exact deterministic sieve, with no probable-prime oracle."""
    bound = max(2, int(bound))
    limit = 2 * bound
    flags = bytearray(b"\x01") * (limit + 1)
    flags[0:2] = b"\x00\x00"
    for p in range(2, isqrt(limit) + 1):
        if flags[p]:
            start = p * p
            flags[start::p] = b"\x00" * (((limit - start) // p) + 1)
    for p in range(bound + 1, limit + 1):
        if flags[p]:
            return p
    raise ArithmeticError("Bertrand's interval unexpectedly contains no prime")


def build_local_hash(A, Q, radius_squared=None):
    """Build the manuscript's exact local additive embedding.

    The default difference radius squared is 64*r.  It covers differences
    between sums of two state points of radius 2*sqrt(r), uniformly over all
    translated state balls.  Returns p, v, D, Q, and enumeration statistics.
    """
    A = _integer_matrix(A)
    Q = sp.Matrix(Q)
    r = A.rows
    if r == 0:
        return {"p": 2, "v": (), "D": [], "Q": Q, "difference_radius_squared": 0,
                "prime_search_bound": 2, "enumeration_nodes": 1}
    radius_squared = sp.Rational(64 * r if radius_squared is None else radius_squared)
    if radius_squared < 0:
        raise ValueError("radius_squared must be nonnegative")
    if any((A[:, j].T * Q * A[:, j])[0] > 1 for j in range(A.cols)):
        raise ValueError("column Q-norms must be at most one")
    enumeration = enumerate_ellipsoid(A, Q, sp.zeros(r, 1), radius_squared, True)
    differences = [d for d in enumeration["points"] if any(d)]
    determinant = Q.det()
    ratio = radius_squared / determinant
    root_floor = isqrt(int(ratio.p) // int(ratio.q))
    bound = max(2, len(differences) + 1, root_floor + 1)
    if not (bound * bound * determinant > radius_squared):
        raise ArithmeticError("short-vector prime bound failed")
    prime = first_prime_after(bound)
    vector = avoid_hyperplanes(differences, prime) if differences else (0,) * r
    return {"p": prime, "v": vector, "D": differences, "Q": Q,
            "difference_radius_squared": radius_squared,
            "prime_search_bound": bound,
            "enumeration_nodes": enumeration["nodes_total"],
            "nodes_by_depth": enumeration["nodes_by_depth"]}
