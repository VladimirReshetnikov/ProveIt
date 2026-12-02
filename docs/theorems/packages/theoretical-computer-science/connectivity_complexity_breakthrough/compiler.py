"""Reference CNF encodings for the paper. Not a fast model counter.

Literals are signed nonzero integers; every helper uses equivalence clauses.
Graph vertices are numbered 0,...,v-1, in the supplied order.
Use signed=False for modular parity, signed=True for integer interpolation.
For the marker projector, supply d instead of a color count.
"""
from itertools import product


class CNF:
    def __init__(self):
        self.n = 0
        self.clauses = []
        self.signs = []

    def var(self):
        self.n += 1
        return self.n

    def add(self, *lits):
        assert all(1 <= abs(x) <= self.n for x in lits)
        if any(-x in lits for x in lits):
            return
        self.clauses.append(tuple(dict.fromkeys(lits)))

    def const(self, value):
        v = self.var()
        self.add(v if value else -v)
        return v

    def gate(self, inputs, fun):
        out = self.var()
        for bits in product((0, 1), repeat=len(inputs)):
            forbid = tuple(-x if b else x for x, b in zip(inputs, bits))
            self.add(*forbid, out if fun(*bits) else -out)
        return out

    def selector(self, out, signed):
        s = self.var()
        self.add(-out, s)
        if signed:
            self.signs.append(self.gate([s, -out], lambda a, b: a & b))
        return s

    def cnf_gate(self, clauses, signed=False):
        out = self.var()
        s = self.selector(out, signed)
        for clause in clauses:
            self.add(-s, *clause)
        return out

    def range_check(self, bits, q):
        """Enforce unsigned little-endian bits < q, with O(log q) gates."""
        if q == 1 << len(bits):
            return
        less = self.const(False)
        equal = self.const(True)
        for i in reversed(range(len(bits))):
            bit = bits[i]
            digit = (q >> i) & 1
            if digit:
                step = self.gate([equal, -bit], lambda a, b: a & b)
                less = self.gate([less, step], lambda a, b: a | b)
            equal = self.gate([equal, bit if digit else -bit], lambda a, b: a & b)
        self.add(less)

    def graph_gate(self, labels, edges, *, signed=False, q=2, d=None):
        assert q >= 1 and (d is None or (signed and d >= 1))
        out = self.var()
        s = self.selector(out, signed)
        prev = self.const(False)
        roots = []
        for l in labels:
            roots.append(self.gate([l, -prev], lambda a, b: a & b))
            prev = self.gate([prev, l], lambda a, b: a | b)
        self.add(-s, prev)
        if d is None:
            width = (q-1).bit_length()
            colors = [[self.var() for _ in range(width)] for _ in labels]
            for bits, l, r in zip(colors, labels, roots):
                self.range_check(bits, q)
                for z in bits:
                    self.add(-z, s)
                    self.add(-z, l)
                    self.add(-z, -r)
            for i, j in edges:
                for z, w in zip(colors[i], colors[j]):
                    self.add(-labels[i], -labels[j], -z, w)
                    self.add(-labels[i], -labels[j], z, -w)
        else:
            marks = [self.var() for _ in labels]
            self.signs.extend(marks)
            for z, l, r in zip(marks, labels, roots):
                self.add(-z, s)
                self.add(-z, l)
                self.add(-z, -r)
            for path in paths(len(labels), edges, d):
                if path[-1] < path[0]:
                    self.add(-marks[path[0]], *(-labels[i] for i in path))
        return out

    def signed_formulas(self):
        """Return (variable count, positive clauses, negative clauses)."""
        p = self.const(False)
        for t in self.signs:
            p = self.gate([p, t], lambda a, b: a ^ b)
        return self.n, self.clauses + [(-p,)], self.clauses + [(p,)]

    def dimacs(self, clauses=None):
        if clauses is None:
            clauses = self.clauses
        return f'p cnf {self.n} {len(clauses)}\n' + ''.join(
            ' '.join(map(str, c)) + ' 0\n' for c in clauses)


def paths(n, edges, d):
    adj = [[] for _ in range(n)]
    for i, j in edges:
        adj[i].append(j)
        adj[j].append(i)
    def walk(path):
        if len(path) > 1:
            yield path
        if len(path) <= d:
            for v in adj[path[-1]]:
                if v not in path:
                    yield from walk(path + (v,))
    for i in range(n):
        yield from walk((i,))


def count(n, clauses, pins=()):
    """Small-instance exact DPLL counter. Includes unused variables."""
    def visit(rem, todo):
        while True:
            if any(not c for c in todo):
                return 0
            if not todo:
                return 1 << rem
            lit = next((c[0] for c in todo if len(c) == 1), None)
            if lit is None:
                break
            todo = [tuple(x for x in c if x != -lit) for c in todo if lit not in c]
            rem -= 1
        v = abs(min(todo, key=len)[0])
        return sum(visit(rem-1, [tuple(x for x in c if x != -lit)
                                for c in todo if lit not in c])
                   for lit in (v, -v))
    return visit(n, list(clauses) + [(p,) for p in pins])


def signed_count(cnf, pins=()):
    n, plus, minus = cnf.signed_formulas()
    return count(n, plus, pins)-count(n, minus, pins)
