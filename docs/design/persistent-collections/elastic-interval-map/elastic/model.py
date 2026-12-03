"""Brute-force reference model: a dictionary id -> [lo, hi]."""


class Model:
    def __init__(self, d=None):
        self.d = dict(d or {})

    def copy(self):
        return Model({k: list(v) for k, v in self.d.items()})

    def insert(self, key, lo, hi):
        self.d[key] = [lo, hi]

    def remove(self, key):
        del self.d[key]

    def insert_gap(self, p, d, mode="before"):
        for v in self.d.values():
            lo, hi = v
            if lo > p or (lo == p and mode == "before"):
                v[0] = lo + d
            if hi > p or (hi == p and mode != "after"):
                v[1] = hi + d

    def delete_gap(self, p, d):
        q = p + d
        for v in self.d.values():
            for j in (0, 1):
                x = v[j]
                if x > p:
                    v[j] = p if x <= q else x - d

    def overlap(self, a, b):
        return sorted((k, lo, hi) for k, (lo, hi) in self.d.items()
                      if lo <= b and hi >= a)

    def stab(self, q):
        return self.overlap(q, q)
