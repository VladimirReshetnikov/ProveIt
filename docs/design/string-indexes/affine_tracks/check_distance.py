"""Exhaustively compare the affine edit metric with ordinary token edit distance.

Everything here is computed from integer point labels, prime-field arithmetic,
and finite enumeration, independently of affine_rope.py. No dependencies.
"""
from collections import deque
from itertools import permutations, product


class TinySpace:
    """Small prime-field vector space with explicit affine maps and coordinates."""

    def __init__(self, prime, dimension):
        self.prime = prime
        self.dimension = dimension
        self.points = list(product(range(prime), repeat=dimension))
        self.labels = range(len(self.points))
        label_for = {point: i for i, point in enumerate(self.points)}
        add = [
            [
                label_for[tuple((a + b) % prime for a, b in zip(x, y))]
                for y in self.points
            ]
            for x in self.points
        ]
        # On a prime field, g is affine iff g(x+y)+g(0)=g(x)+g(y).
        self.maps = [
            g for g in permutations(self.labels)
            if all(add[g[add[x][y]]][g[0]] == add[g[x]][g[y]]
                   for x in self.labels for y in self.labels)
        ]
        self.coordinate_tables = {}

    def coordinates(self, basis, target):
        """Affine expansion in an independent list, by explicit enumeration."""
        if basis not in self.coordinate_tables:
            table = {}
            for coefficients in product(range(self.prime), repeat=len(basis)):
                if sum(coefficients) % self.prime != 1:
                    continue
                value = tuple(
                    sum(c * self.points[label][axis] for c, label
                        in zip(coefficients, basis)) % self.prime
                    for axis in range(self.dimension)
                )
                assert value not in table
                table[value] = coefficients
            self.coordinate_tables[basis] = table
        return self.coordinate_tables[basis].get(self.points[target])

    def encode(self, word):
        tokens = []
        for position, target in enumerate(word):
            indices = []
            basis = ()
            for j in reversed(range(position)):
                if self.coordinates(basis, word[j]) is None:
                    indices.append(j)
                    basis += (word[j],)
            coeffs = self.coordinates(basis, target)
            token = None if coeffs is None else tuple(
                (position - j, c) for j, c in zip(indices, coeffs) if c
            )
            tokens.append(token)
        return tuple(tokens)


def edit_distance(left, right):
    previous = list(range(len(right) + 1))
    for i, x in enumerate(left, start=1):
        current = [i]
        for j, y in enumerate(right, start=1):
            current.append(min(current[-1] + 1, previous[j] + 1,
                               previous[j - 1] + (x != y)))
        previous = current
    return previous[-1]


def orbit_table(space, cap):
    """Choose the first lexicographic word in every whole-affine orbit."""
    table = {}
    reps = []
    for length in range(cap + 1):
        for word in product(space.labels, repeat=length):
            if word in table:
                continue
            orbit_id = len(reps)
            reps.append(word)
            for g in space.maps:
                image = tuple(g[x] for x in word)
                table[image] = orbit_id
    return table, reps


def neighbors(word, space, table, cap):
    """One paid edit, with free whole-word affine maps absorbed by the orbit."""
    ids = set()
    for index in range(len(word)):
        before, after = word[:index], word[index + 1:]
        ids.add(table[before + after])
        for x in space.labels:
            ids.add(table[before + (x,) + after])
    if len(word) < cap:
        for index in range(len(word) + 1):
            for x in space.labels:
                ids.add(table[word[:index] + (x,) + word[index:]])
    for start in range(len(word)):
        for stop in range(start + 1, len(word) + 1):
            middle = word[start:stop]
            for g in space.maps:
                image = tuple(g[x] for x in middle)
                ids.add(table[word[:start] + image + word[stop:]])
    ids.discard(table[word])
    return ids


def verify(prime, dimension, endpoint_limit):
    space = TinySpace(prime, dimension)
    # Direct point edits cost at most L. Any path reaching a peak length P
    # needs at least 2P-|X|-|Y| indels. Thus this cap preserves exact optima.
    cap = 3 * endpoint_limit // 2
    table, reps = orbit_table(space, cap)
    graph = [neighbors(word, space, table, cap) for word in reps]
    for i, edges in enumerate(graph):
        assert all(i in graph[j] for j in edges)
    endpoints = [i for i, w in enumerate(reps) if len(w) <= endpoint_limit]
    tokens = [space.encode(reps[i]) for i in endpoints]
    for word, orbit in table.items():
        if len(word) <= endpoint_limit:
            assert space.encode(word) == tokens[orbit]
    assert len(set(tokens)) == len(endpoints)

    # Check the two explicit extremal families outside the BFS length cap.
    zero = (0,) * dimension
    units = tuple(tuple(int(i == j) for i in range(dimension))
                  for j in range(dimension))
    frame_points = (zero,) + units
    frame = tuple(space.points.index(x) for x in frame_points)
    shifted = tuple(space.points.index(tuple((a + b) % prime
                    for a, b in zip(x, units[0]))) for x in frame_points)
    assert edit_distance(space.encode(frame * 3),
                         space.encode(frame + shifted + frame)) == 2 * len(frame)
    a, b = (frame[0],) * 3, (frame[0],) * 2 + (frame[1],) * 2
    assert edit_distance(space.encode(a), space.encode(b)) == 1
    assert table[b] not in graph[table[a]]

    max_ratio = (0, 1)
    max_inverse = (0, 1)
    for i in endpoints:
        distances = {i: 0}
        active = deque([i])
        while active:
            v = active.popleft()
            for w in graph[v]:
                if w not in distances:
                    distances[w] = distances[v] + 1
                    active.append(w)
        for j in endpoints:
            delta = distances[j]
            e = edit_distance(tokens[i], tokens[j])
            assert delta <= 2 * e and e <= 2 * (dimension + 1) * delta, (
                prime, dimension, reps[i], reps[j], e, delta)
            if e * max_ratio[1] > max_ratio[0] * delta:
                max_ratio = e, delta
            if delta * max_inverse[1] > max_inverse[0] * e:
                max_inverse = delta, e
    print(f"F_{prime}^{dimension}, endpoints length <= {endpoint_limit}, "
          f"BFS cap {cap}, {len(reps)} graph vertices, "
          f"{len(endpoints) ** 2} ordered orbit pairs; "
          f"max e/delta = {max_ratio[0]}/{max_ratio[1]}, "
          f"max delta/e = {max_inverse[0]}/{max_inverse[1]}")


if __name__ == "__main__":
    verify(5, 1, 4)
    verify(2, 2, 5)
