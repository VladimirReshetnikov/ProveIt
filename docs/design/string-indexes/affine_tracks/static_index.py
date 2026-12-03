"""Exact read-only index for affine LCE. Python 3.10+, no dependencies."""
from itertools import chain


def suffix_array(symbols):
    """Prefix doubling with two stable counting sorts per round."""
    n = len(symbols)
    ranks = list(symbols)  # positive, dense integers
    order = sorted(range(n), key=ranks.__getitem__)
    step = 1
    while step < n:
        classes = max(ranks) + 1
        next_ranks = ranks[step:] + [0] * step
        for keys in (next_ranks, ranks):
            counts = [0] * classes
            for i in order:
                counts[keys[i]] += 1
            start = 0
            for i, count in enumerate(counts):
                counts[i], start = start, start + count
            sorted_order = [0] * n
            for i in order:
                key = keys[i]
                sorted_order[counts[key]] = i
                counts[key] += 1
            order = sorted_order
        new = [0] * n
        group = 0
        last = None
        for i in order:
            pair = ranks[i], next_ranks[i]
            if pair != last:
                group += 1
                last = pair
            new[i] = group
        ranks = new
        if group == n:
            break
        step *= 2
    return order


class RangeMin:
    """Constant-time inclusive minima with linear space on a word RAM."""
    def __init__(self, values):
        self.values = values
        self.block = max(1, len(values).bit_length() // 2)
        self.masks = []
        minima = []
        for start in range(0, len(values), self.block):
            part = values[start:start + self.block]
            minima.append(min(part))
            stack = []
            mask = 0
            for j, value in enumerate(part):
                while stack and part[stack[-1]] >= value:
                    mask ^= 1 << stack.pop()
                stack.append(j)
                mask |= 1 << j
                self.masks.append(mask)
        self.levels = [minima]
        width = 1
        while 2 * width <= len(minima):
            prev = self.levels[-1]
            self.levels.append([min(x, y) for x, y in zip(prev, prev[width:])])
            width *= 2

    def _within(self, i, j):
        lo = i % self.block
        mask = (self.masks[j] >> lo) << lo
        first = (mask & -mask).bit_length() - 1
        return self.values[i - lo + first]

    def query(self, i, j):
        a, b = i // self.block, j // self.block
        if a == b:
            return self._within(i, j)
        best = min(self._within(i, (a + 1) * self.block - 1),
                   self._within(b * self.block, j))
        count = b - a - 1
        if count:
            k = count.bit_length() - 1
            row = self.levels[k]
            best = min(best, row[a + 1], row[b - (1 << k)])
        return best


class FrozenTracks:
    """Build from self-contained token sequences for a common dimension and field."""
    def __init__(self, tracks):
        self.tracks = [tuple(track) for track in tracks]
        flat = list(chain.from_iterable(self.tracks))
        self.starts = []
        offset = 0
        for track in self.tracks:
            self.starts.append(offset)
            offset += len(track)
        # A temporary array sorted by exact tokens assigns integer ranks.
        # Empty tuple stands for NEW; each actual dependency has nonempty support.
        keys = [token or () for token in flat]
        ids = [0] * len(keys)
        prev, rank = None, 0
        for i in sorted(range(len(keys)), key=keys.__getitem__):
            if keys[i] != prev:
                rank += 1
                prev = keys[i]
            ids[i] = rank
        sa = suffix_array(ids)
        self.rank = [0] * len(sa)
        for rank, i in enumerate(sa):
            self.rank[i] = rank
        common = [0] * len(sa)
        length = 0
        for i, rank in enumerate(self.rank):
            if rank == 0:
                length = 0
                continue
            j = sa[rank - 1]
            while max(i, j) + length < len(ids) and ids[i+length] == ids[j+length]:
                length += 1
            common[rank] = length
            length = max(length - 1, 0)
        self.minima = RangeMin(common)

    def _literal(self, i, j, cap):
        if i == j or cap == 0:
            return cap
        lo, hi = sorted((self.rank[i], self.rank[j]))
        return min(self.minima.query(lo + 1, hi), cap)

    def affine_lce(self, a, i, b, j, limit=None):
        """Affine longest common extension from two zero-based offsets."""
        x, y = self.tracks[a], self.tracks[b]
        if not 0 <= i <= len(x) or not 0 <= j <= len(y):
            raise IndexError("track offset outside endpoints")
        cap = min(len(x) - i, len(y) - j)
        if limit is not None:
            if limit < 0:
                raise ValueError("negative limit")
            cap = min(cap, limit)
        h = 0
        while h < cap:
            h += self._literal(self.starts[a]+i+h, self.starts[b]+j+h, cap-h)
            if h == cap:
                break
            s, t = x[i+h], y[j+h]
            # Increasing backward offsets make the largest distance available.
            if (s is not None and s[-1][0] <= h) or (t is not None and t[-1][0] <= h):
                break
            h += 1
        return h
