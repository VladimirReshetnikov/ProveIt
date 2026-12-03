"""Validate suffix sorting, range minima, and all short frozen affine LCEs."""
from itertools import product
from random import Random
from affine_rope import AffineRope
from static_index import FrozenTracks, RangeMin, suffix_array
from verify import literal_tokens


def main():
    rng = Random(808)
    for n in range(180):
        a = [rng.randrange(1, 20) for _ in range(n)]
        assert suffix_array(a) == sorted(range(n), key=lambda i: a[i:])
        rmq = RangeMin(a)
        for j in range(n):
            for i in range(j+1):
                assert rmq.query(i, j) == min(a[i:j+1])
    counts = 0
    for d, p in ((1, 3), (2, 2)):
        pts = list(product(range(p), repeat=d))
        tracks = [[], [pts[0]]*10] + [list(s) for s in product(pts, repeat=3)]
        for _ in range(6):
            tracks.append(rng.choices(pts, k=13))
        roots = [AffineRope(x, d=d, p=p) for x in tracks]
        idx = FrozenTracks(x.tokens() for x in roots)
        starts = [(a, i, literal_tokens(x[i:], p))
                  for a, x in enumerate(tracks) for i in range(len(x)+1)]
        for a, i, x in starts:
            for b, j, y in starts:
                cap = min(len(x), len(y))
                want = next((h for h in range(cap) if x[h] != y[h]), cap)
                assert idx.affine_lce(a, i, b, j) == want
                counts += 1
    print(f"{counts:,} frozen affine LCE queries passed; all suffix arrays and RMQs passed.")
if __name__ == "__main__":
    main()
