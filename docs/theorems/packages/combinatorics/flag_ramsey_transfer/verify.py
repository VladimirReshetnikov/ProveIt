#!/usr/bin/env python3
"""Finite regression tests for the ordered-flag marking and schedule lemmas.

Standard library only. Exhaustive checks are intentionally small. They do not
prove the asymptotic transfer or test the imported compression arguments.
"""
from itertools import product, combinations
from functools import lru_cache
from random import Random
from math import ceil, log


def require(cond, msg):
    if not cond:
        raise AssertionError(msg)


class Flags:
    def __init__(self, d, q):
        self.d, self.q = d, q
        self.zero = (0,) * (d + 1)
        pts = []
        for x in product(range(q), repeat=d + 1):
            if any(x) and next(v for v in x if v) == 1:
                pts.append(x)
        self.pts = tuple(pts)
        self.n = len(pts)
        self.inc = tuple(tuple(self.dot(a, b) == 0 for b in pts) for a in pts)
        self.flags = tuple((a, b) for a in range(self.n) for b in range(self.n)
                           if self.inc[a][b])
        self.M = len(self.flags)
        self.rank = {q**r: r for r in range(d + 2)}
        self.empty = tuple(frozenset([self.zero]) for _ in pts)
        self.K = 70 * (d + 1)
        self.H = (d + 1) * (1 + ceil(16 * (d + 1) * q * log(self.n)))

    def dot(self, x, y):
        return sum(a*b for a, b in zip(x, y)) % self.q

    def edge(self, f, g):
        a, b = f
        c, y = g
        return self.inc[a][y] and not self.inc[c][b]

    def consistent(self, seq):
        return not any(self.edge(x, y) for x, y in combinations(seq, 2))

    @lru_cache(maxsize=8192)
    def ranks(self, state):
        ranks = tuple(self.rank[len(v)] for v in state)
        return ranks, tuple(tuple(y for y, r in enumerate(ranks) if r == j)
                            for j in range(self.d + 2))

    def classify(self, state, flag):
        a, b = flag
        ranks, sets = self.ranks(state)
        r = ranks[b]
        if r > self.d or any(self.dot(self.pts[a], v) for v in state[b]):
            return 'incompatible', None
        j = max(range(r + 1), key=lambda j: len(sets[j]))
        Z = sets[j]
        assert Z
        if 16*self.q*sum(self.pts[b] in state[y] for y in Z) >= len(Z):
            return 'popular', j
        if 8*self.q*sum(self.inc[a][y] for y in Z) <= len(Z):
            return 'poor', j
        return 'expensive', j

    @lru_cache(maxsize=8192)
    def extend(self, V, b):
        v = self.pts[b]
        return frozenset(tuple((x + c*y) % self.q for x, y in zip(w, v))
                         for w in V for c in range(self.q))

    def update(self, state, flag):
        a, b = flag
        return tuple(self.extend(V, b) if self.inc[a][y] else V
                     for y, V in enumerate(state))

    @lru_cache(maxsize=4096)
    def cheap(self, state):
        D = frozenset(f for f in self.flags
                      if self.classify(state, f)[0] in ('popular', 'poor'))
        require(len(D) <= self.K*self.q**self.d, 'cheap-domain bound')
        return D

    def scan(self, seq, indices):
        state = self.empty
        history = []
        for i, flag in zip(indices, seq):
            ty, j = self.classify(state, flag)
            require(ty != 'incompatible', 'consistent tuple became incompatible')
            if ty == 'expensive':
                oldrank, _ = self.ranks(state)
                new = self.update(state, flag)
                newrank, _ = self.ranks(new)
                s0 = sum(r <= j for r in oldrank)
                s1 = sum(r <= j for r in newrank)
                require(all(x <= y for x, y in zip(oldrank, newrank)), 'rank decreased')
                require((s0-s1)*16*(self.d+1)*self.q >= s0, 'cumulative decrease')
                history.append((i, flag))
                state = new
            else:
                require(flag in self.cheap(state), 'cheap flag not in domain')
        require(len(history) <= self.H, 'exception count')
        return tuple(history)

    def replay(self, stream, history):
        state = self.empty
        exc = dict(history)
        selected = set()
        for i, f in enumerate(stream):
            if i in exc:
                state = self.update(state, exc[i])
            elif f in self.cheap(state):
                selected.add(i)
        return selected

    def test_incidence(self):
        d, q = self.d, self.q
        Q = lambda j: sum(q**r for r in range(j+1))
        require(self.n == Q(d) and self.M == Q(d)*Q(d-1), 'flag alphabet')
        for a in range(self.n):
            for c in range(self.n):
                n = sum(x and y for x, y in zip(self.inc[a], self.inc[c]))
                require(n == (Q(d-1) if a == c else Q(d-2)), 'incidence Gram matrix')


def test_small_exhaustive():
    model = Flags(2, 2)
    model.test_incidence()
    count = 0
    for seq in product(model.flags, repeat=3):
        edges = [model.edge(x, y) for x, y in combinations(seq, 2)]
        require(not all(edges), 'triangle in ordered PG(2,2) flag graph')
        if not any(edges):
            count += 1
            inds = [1, 3, 7]
            stream = [model.flags[0]] * 9
            for i, f in zip(inds, seq):
                stream[i] = f
            hist = model.scan(seq, inds)
            J = model.replay(stream, hist)
            require(set(inds) - set(dict(hist)) <= J, 'schedule capture (exhaustive)')
    print(f'PG(2,2): checked {model.M**3} ordered triples; {count} consistent triples captured')
    model.ranks.cache_clear(); model.extend.cache_clear(); model.cheap.cache_clear()


def test_sampled():
    rng = Random(20261202)
    for d, q in [(2, 3), (3, 2), (4, 2), (5, 2)]:
        model = Flags(d, q)
        model.test_incidence()
        trials = 35 if d < 5 else 12
        total_selected = 0
        total_expensive = 0
        for _ in range(trials):
            stream = [rng.choice(model.flags) for i in range(25)]
            # Independent set chosen adaptively from the actual labels.
            selected = []
            for i, f in enumerate(stream):
                if all(not model.edge(stream[j], f) for j in selected):
                    selected.append(i)
            seq = [stream[i] for i in selected]
            require(model.consistent(seq), 'greedy independent set')
            hist = model.scan(seq, selected)
            J = model.replay(stream, hist)
            require(set(selected) - set(dict(hist)) <= J, 'schedule capture (sampled)')
            total_selected += len(selected)
            total_expensive += len(hist)
            # Check clique bound on this ordered stream; a forbidden clique
            # is equivalent to all forward pairs passing the flag edge rule.
            for indices in combinations(range(len(stream)), d+1):
                require(not all(model.edge(stream[i], stream[j])
                                for i, j in combinations(indices, 2)), 'forbidden clique')
            # A fictitious history is independent of the sampled stream.
            # Replay on arbitrary flag values: domains are defined even when
            # the sequence would not be a valid marking history.
            fake = tuple((i, rng.choice(model.flags)) for i in (1, 4, 7))
            model.replay(stream, fake)
        print(f'PG({d},{q}): {trials} streams; {total_selected} selected slots; '
              f'{total_expensive} exceptional slots; incidence, clique, replay checks passed')
        model.ranks.cache_clear(); model.extend.cache_clear(); model.cheap.cache_clear()


def test_exponents():
    cases = [((5, 4), 0, (6, 5, 7, 10)), ((5, 5), 0, (7, 6, 9, 12)),
             ((6, 6), 0, (9, 8, 12, 16)), ((6, 6), 1, (10, 9, 13, 18)),
             ((10, 10), 0, (17, 16, 24, 32)), ((10, 6, 4), 2, (17, 16, 22, 32))]
    for ss, h, expected in cases:
        A = sum(s-2 for s in ss) + h
        B = sum(s-2 for s in ss[1:])
        got = (A+1, A, A+B, 2*A)
        require(got == expected, 'table arithmetic')
        require(2*A-(A+B) == ss[0]-2+h, 'saving identity')
    print('All 6 exponent table rows verified.')


if __name__ == '__main__':
    test_small_exhaustive()
    test_sampled()
    test_exponents()
    print('PASS: finite regression checks only; no asymptotic or formal proof certification.')
