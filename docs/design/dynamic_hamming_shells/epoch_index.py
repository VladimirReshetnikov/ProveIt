"""Two-generation shell cache for EpochRadialIndex.

The cache builder uses integer Walsh butterflies, the Krawtchouk eigenvalues
of Hamming spheres, and exact rational inverse scaling. Each yield in a
rebuild is a constant-size arithmetic work unit. Python containers provide a
reference implementation; their allocation and hashing are not real-time.
The online suffix backend is selected by the constructor.
"""

from collections import deque
from fractions import Fraction
from math import comb

from radial_index import RadialIndex
from tensor_transform import TensorDistanceTransform


def krawtchouk_table(dimension):
    """table[r][w] is the Walsh eigenvalue of shell r on weight w."""
    return [
        [
            sum((-1) ** j * comb(w, j) * comb(dimension - w, r - j)
                for j in range(max(0, r - dimension + w), min(w, r) + 1))
            for w in range(dimension + 1)
        ]
        for r in range(dimension + 1)
    ]


def walsh_steps(values):
    """Perform the unnormalized Walsh transform, yielding after each butterfly."""
    half = 1
    while half < len(values):
        for start in range(0, len(values), 2 * half):
            for left in range(start, start + half):
                right = left + half
                a, b = values[left], values[right]
                values[left], values[right] = a + b, a - b
                yield
        half *= 2


def advance(steps, budget):
    """Run at most budget next() calls. Return None once the task finishes."""
    if steps is not None:
        for _ in range(budget):
            try:
                next(steps)
            except StopIteration:
                return None
    return steps


def retire_steps(index, log):
    """Spread destruction of the retired hot state's entries over one epoch."""
    for channels in index.channels:
        for transform in channels:
            while transform.middle:
                transform.middle.popitem()
                yield
            yield
    while log:
        log.pop()
        yield


class EpochRadialIndex:
    """Add radial profiles and read exact shell sums; rotate every B updates.

    A readable cache covers older epochs. At most two online indexes carry
    updates not yet in the cache. The default tensor backend and epoch length
    B = ceil(N / update-degree) give the exponent in the paper.
    """

    def __init__(self, dimension, epoch_length=None, backend=TensorDistanceTransform):
        self.active = RadialIndex(dimension, backend=backend)
        if epoch_length is None:
            degree = max(transform.max_update_gates
                         for channels in self.active.channels for transform in channels)
            epoch_length = (self.active.size + degree - 1) // degree
        if not isinstance(epoch_length, int) or epoch_length < 1:
            raise ValueError("epoch length must be a positive integer")
        self.dimension = dimension
        self.size = 1 << dimension
        self.epoch_length = epoch_length
        self.frozen = None
        self._active_log = deque()
        self._frozen_log = None
        self._builder = None
        self._retirement = None
        self._completed = [[0] * self.size for _ in range(dimension + 1)]
        self._next_cache = [[0] * self.size for _ in range(dimension + 1)]
        self._work = [0] * self.size
        self._spectrum = [0] * self.size
        self._weight = [x.bit_count() for x in range(self.size)]
        self._kraw = krawtchouk_table(dimension)
        self._inverse_size = Fraction(1, self.size)

        radii = dimension + 1
        butterflies = dimension * self.size // 2
        yields = self.size + radii * (4 * self.size + epoch_length + 2 * butterflies)
        self.build_budget = (yields + epoch_length) // epoch_length
        max_gates_per_update = sum(transform.max_update_gates
                                   for channels in self.active.channels
                                   for transform in channels)
        retire_yields = epoch_length * (max_gates_per_update + 1) + radii ** 2
        self.retire_budget = (retire_yields + epoch_length) // epoch_length
        self.cached_epochs = 0

    @property
    def intersections(self):
        """Sparse lists of the Hamming scheme intersection numbers by query radius."""
        return self.active.intersections

    def _rebuild(self, log):
        # The frozen log contains (center, profile) records. First accumulate
        # the spectrum of the whole field increment represented by this log.
        for k in range(self.size):
            self._spectrum[k] = 0
            yield
        for s, eigenvalues in enumerate(self._kraw):
            for x in range(self.size):
                self._work[x] = 0
                yield
            for center, profile in log:
                self._work[center] += profile[s]
                yield
            yield from walsh_steps(self._work)
            for k, w in enumerate(self._weight):
                self._spectrum[k] += self._work[k] * eigenvalues[w]
                yield

        # Every shell is a convolution, diagonal in the same Fourier basis.
        for r, eigenvalues in enumerate(self._kraw):
            for k, w in enumerate(self._weight):
                self._work[k] = self._spectrum[k] * eigenvalues[w]
                yield
            yield from walsh_steps(self._work)
            for x in range(self.size):
                self._next_cache[r][x] = (
                    self._completed[r][x] + self._work[x] * self._inverse_size
                )
                yield

    def _rotate(self):
        if self._retirement is not None:
            raise RuntimeError("retirement budget exhausted before epoch boundary")
        if self.frozen is not None:
            if self._builder is not None:
                raise RuntimeError("rebuild budget exhausted before epoch boundary")
            self._completed, self._next_cache = self._next_cache, self._completed
            self.cached_epochs += 1
            self._retirement = retire_steps(self.frozen, self._frozen_log)
        self.frozen = self.active
        self._frozen_log = self._active_log
        self.active = self.frozen.empty_copy()
        self._active_log = deque()
        self._builder = self._rebuild(self._frozen_log)

    def add_profile(self, center, profile):
        profile = tuple(profile)
        self.active.add_profile(center, profile)
        self._active_log.append((center, profile))
        self._builder = advance(self._builder, self.build_budget)
        self._retirement = advance(self._retirement, self.retire_budget)
        if len(self._active_log) == self.epoch_length:
            self._rotate()

    def add_point(self, center, change):
        self.add_profile(center, (change,) + (0,) * self.dimension)

    def histogram(self, center):
        result = self.active.histogram(center)
        for r in range(self.dimension + 1):
            result[r] += self._completed[r][center]
        if self.frozen is not None:
            for r, value in enumerate(self.frozen.histogram(center)):
                result[r] += value
        return result

    def weight(self, center):
        return self.histogram(center)[0]
