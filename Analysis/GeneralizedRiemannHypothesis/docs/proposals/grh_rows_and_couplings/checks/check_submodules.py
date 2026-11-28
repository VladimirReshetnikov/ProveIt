from fractions import Fraction
from itertools import product
from math import gcd

def check(n, k):
    vec = tuple(product(range(n), repeat=k))
    rows = [a for a in vec if gcd(n, *a)==1]
    seen = {frozenset([(0,)*k])}
    pending = list(seen)
    while pending:
        W = pending.pop()
        sizes = [len({sum(x*y for x, y in zip(v,a))%n for v in W}) for a in rows]
        assert len(W)*sum(Fraction(1, m**k) for m in sizes) == len(rows)
        for v in vec:
            if v in W:
                continue
            extension = frozenset(tuple((x+t*y)%n for x,y in zip(w,v)) for w in W for t in range(n))
            if extension not in seen:
                seen.add(extension)
                pending.append(extension)
    return len(seen), len(rows)*len(seen)

if __name__ == "__main__":
    results = [check(n,k) for n,k in [(2,3),(3,3),(4,2),(4,3),(6,2),(8,2),(9,2),(12,2)]]
    assert tuple(map(sum, zip(*results))) == (368, 21036)
    print("368 submodules and 21036 row/submodule incidences passed.")
