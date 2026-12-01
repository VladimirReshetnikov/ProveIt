"""Exact 3D quadratic and 4D rational witnesses for a square-root incidence graph.

Run: python graphcheck.py [--export graph_example.json]
Check saved coordinates: python graphcheck.py --verify graph_example.json
Requires Python 3 and SymPy. Every zero test is exact.
"""
import argparse
import json
from itertools import combinations
from random import Random

from sympy import Matrix, QQ, Rational, sqrt

K = QQ.algebraic_field(sqrt(2))
root = K.from_sympy(sqrt(2))


def cross(x, y):
    return [x[1]*y[2]-x[2]*y[1], x[2]*y[0]-x[0]*y[2],
            x[0]*y[1]-x[1]*y[0]]


def dot(x, y):
    return sum((a*b for a, b in zip(x, y)), K.zero)


def coefficients(z):
    """Rational constant and radical coefficients of z."""
    c = [Rational(t.numerator, t.denominator) for t in z.to_list()]
    return ([0, 0] + c)[-2:][::-1]


def pair_is_proportional(x, y):
    return all(x[i]*y[j] == x[j]*y[i] for i, j in combinations(range(len(x)), 2))


def verify(vectors, edges):
    for u, v in combinations(vectors, 2):
        a, b = vectors[u], vectors[v]
        if pair_is_proportional(a, b) or (not dot(a, b)) != (frozenset((u, v)) in edges):
            return False
    return all(dot(v, v) for v in vectors.values())


def qrows(A):
    return [[K.from_sympy(Rational(x)) for x in row] for row in A.tolist()]


def transform(A, v):
    return [dot(row, v) for row in A]


def verify_saved(path):
    """Check the exported certificates using exact field arithmetic."""
    with open(path, encoding="utf-8") as stream:
        data = json.load(stream)
    point_names = data["point_vertices"]
    neighborhoods = data["line_neighborhoods"]
    vertex_names = set(point_names) | set(neighborhoods)
    edges = {frozenset((point, line))
             for line, points in neighborhoods.items() for point in points}
    quadratic = {
        name: [K.from_sympy(Rational(a) + Rational(b)*sqrt(2))
               for a, b in coordinates]
        for name, coordinates in data["quadratic_dimension_3"].items()
    }
    rational = {
        name: [K.from_sympy(Rational(value)) for value in coordinates]
        for name, coordinates in data["rational_dimension_4"].items()
    }
    assert set(quadratic) == set(rational) == vertex_names
    assert all(len(vector) == 3 for vector in quadratic.values())
    assert all(len(vector) == 4 for vector in rational.values())
    assert verify(quadratic, edges)
    assert verify(rational, edges)
    print(f"Verified both saved certificates on {len(vertex_names)} vertices.")


def find_witness(pts, lines, edges, rng):
    n = len(next(iter(pts.values())))
    for _ in range(500):
        A = Matrix(n, n, lambda i, j: rng.randint(-5, 5))
        if A.det() == 0:
            continue
        left, right = qrows(A), qrows(A.inv().T)
        result = {k: transform(left, v) for k, v in pts.items()}
        result.update({k: transform(right, v) for k, v in lines.items()})
        if verify(result, edges):
            return result
    raise ArithmeticError("Search budget exhausted")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", metavar="PATH")
    parser.add_argument("--verify", metavar="PATH")
    args = parser.parse_args()
    if args.verify:
        verify_saved(args.verify)
        return
    pts = {k: [K(i) if isinstance(i, int) else i for i in v] for k, v in {
        "O":(0,0,1), "I":(1,0,0), "J":(0,1,0), "U":(1,1,1),
        "A":(1,0,1), "B":(0,1,1), "D":(1,-1,0), "C":(0,2,1),
        "X":(root,0,1), "Y":(0,root,1), "W":(1,-root,0)}.items()}
    lines, members = {}, {}
    for x, y in combinations(pts.values(), 2):
        n = cross(x, y)
        assert any(n)
        inc = [p for p, v in pts.items() if not dot(n, v)]
        name = "L_" + "".join(inc)
        lines[name], members[name] = n, inc
    edges = {frozenset((p, l)) for l, inc in members.items() for p in inc}
    rng = Random(1492)
    alg3 = find_witness(pts, lines, edges, rng)

    # Use x+2y+5z as denominator. Coordinates in the affine K-plane
    # K^2 become four rational coordinates relative to the basis (1, sqrt(2)).
    affine = {}
    for p, (x,y,z) in pts.items():
        den = x + 2*y + 5*z
        affine[p] = Matrix(coefficients(x/den) + coefficients(y/den))

    # Multiplication by sqrt(2) in each of the two K-coordinates.
    def times_root(v):
        a,b,c,d = v
        return Matrix([2*b,a,2*d,c])

    for _ in range(500):
        projection = Matrix(3, 4, lambda i,j: rng.randint(-5,5))
        pts4 = {p: [*list(projection*v), 1] for p,v in affine.items()}
        normals4 = {}
        for l, inc in members.items():
            p, q = inc[:2]
            direction = affine[q] - affine[p]
            a, b = projection*direction, projection*times_root(direction)
            n = a.cross(b)
            normals4[l] = [*list(n), -n.dot(projection*affine[p])]
        if all((sum(a*b for a,b in zip(v, normals4[l])) == 0) == (p in inc)
               for p,v in pts4.items() for l,inc in members.items()):
            break
    else:
        raise ArithmeticError("No valid projection in search budget")
    lift = lambda v: [K.from_sympy(Rational(x)) for x in v]
    rat4 = find_witness({p: lift(v) for p,v in pts4.items()},
                        {l: lift(v) for l,v in normals4.items()}, edges, rng)
    assert all(coefficients(z)[1] == 0 for v in rat4.values() for z in v)
    n = len(pts)+len(lines)
    print(f"{len(pts)} points, {len(lines)} lines, {n} vertices, {len(edges)} edges.")
    print(f"All {n*(n-1)//2} unordered pairs pass in each of the two witnesses.")
    if args.export:
        data = {
            "quadratic_coordinate_convention": "[a,b] denotes a+b*sqrt(2), rational strings",
            "point_vertices": list(pts),
            "line_neighborhoods": members,
            "quadratic_dimension_3": {
                k: [[str(c) for c in coefficients(z)] for z in v] for k,v in alg3.items()},
            "rational_dimension_4": {
                k: [str(coefficients(z)[0]) for z in v] for k,v in rat4.items()}}
        with open(args.export, "w", encoding="utf-8") as stream:
            json.dump(data, stream, indent=2)
            stream.write("\n")


if __name__ == "__main__":
    main()
