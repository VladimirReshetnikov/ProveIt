"""Static k-outlier queries on arbitrary aligned subtracks over a prime field."""

from heapq import merge
from itertools import combinations

from affine_rope import AffineRope, _basis, _solve
from static_index import FrozenTracks


class FrozenConsensus:
    """Immutable tracks with suffix bases and an exact static affine LCE index."""
    def __init__(self, tracks, *, d=2, p=101):
        ropes = [AffineRope(points, d=d, p=p) for points in tracks]
        self.points = [rope.points() for rope in ropes]
        self.d, self.p = d, p
        self.index = FrozenTracks(rope.tokens() for rope in ropes)
        self.bases = []
        for points in self.points:
            n = len(points)
            bases = [()] * (n+1)
            for i in reversed(range(n)):
                bases[i] = _basis(((i,points[i]),) + bases[i+1], p)
            self.bases.append(bases)

    def _sample(self, a, start, end, rounds):
        bases = self.bases[a]
        holes = []
        for _ in range(rounds):
            layer = ()
            left = start
            for right in (*holes, end):
                if left < right:
                    candidates = tuple((j,pt) for j,pt in bases[left] if j < right)
                    layer = _basis(layer + candidates, self.p)
                left = right+1
            if not layer:
                break
            holes = list(merge(holes, (i for i, _ in layer)))
        return holes

    def _mismatches(self, a, i, b, j, length, source, target, k):
        """Jump over runs accounted for by the candidate partial map."""
        out = []
        yr = self.points[b]
        done = 0
        while done < length:
            left, right = i+done, j+done
            h = self.index.affine_lce(a,left,b,right,length-done)
            for loc, x in self.bases[a][left]:
                if loc >= left+h:
                    break
                coefficients = _solve(source, x+(1,), self.p)
                if coefficients is None:
                    h = loc-left
                    break
                image = tuple(sum(c*t for c,t in zip(coefficients,col)) % self.p
                              for col in zip(*target))
                if image != yr[right+loc-left]:
                    h = loc-left
                    break
            done += h
            if done == length:
                break
            if len(out) == k:
                return None
            out.append(done)
            done += 1
        return tuple(out)

    def matching_except(self, a, i, b, j, length, k):
        """Return ≤k discarded offsets relative to the two aligned starts, or None."""
        xr, yr = self.points[a], self.points[b]
        if k < 0 or length < 0:
            raise ValueError("negative length or deletion budget")
        if not (0 <= i <= len(xr)-length and 0 <= j <= len(yr)-length):
            raise IndexError("invalid subtrack")
        if length <= k:
            return tuple(range(length))
        sample = self._sample(a,i,i+length,k+1)
        rank = sum(t < i+length for t, _ in self.bases[a][i])
        for size in range(rank, 0, -1):
            for offsets in combinations(sample, size):
                src = tuple(xr[t] for t in offsets)
                tar = tuple(yr[j+t-i] for t in offsets)
                if len(_basis(enumerate(src), self.p)) != size:
                    continue
                if len(_basis(enumerate(tar), self.p)) != size:
                    continue
                lifted = tuple(x+(1,) for x in src)
                result = self._mismatches(a,i,b,j,length,lifted,tar,k)
                if result is not None:
                    return result
        return None
