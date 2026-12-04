"""Maintain exact total ordered pair weights at each Hamming distance."""

from fractions import Fraction
from math import comb

from epoch_index import EpochRadialIndex
from tensor_transform import TensorDistanceTransform


class PairDistribution:
    """D[j] = sum_{dist(x,y)=j} w[x]*w[y], over ordered pairs, including x=y."""

    def __init__(self, dimension, backend=TensorDistanceTransform, epoch_length=None):
        self.index = EpochRadialIndex(dimension, backend=backend, epoch_length=epoch_length)
        self.shell_sizes = [comb(dimension, h) for h in range(dimension + 1)]
        self._pairs = [0] * (dimension + 1)

    def add_profile(self, center, profile):
        profile = tuple(profile)
        if len(profile) != len(self.shell_sizes):
            raise ValueError("profile needs dimension + 1 entries")
        if any(not isinstance(value, (int, Fraction)) for value in profile):
            raise TypeError("weights must be integers or fractions")
        old_histogram = self.index.histogram(center)
        # The mixed term occurs twice and the new profile's self term once.
        weights = [2 * old + size * value for old, size, value in
                   zip(old_histogram, self.shell_sizes, profile)]
        change = [sum(weights[h] * profile[s] * count for s, h, count in terms)
                  for terms in self.index.intersections]
        self.index.add_profile(center, profile)
        self._pairs = [old + delta for old, delta in zip(self._pairs, change)]

    def add_point(self, center, change):
        self.add_profile(center, (change,) + (0,) * self.index.dimension)

    def ordered_pairs(self):
        return tuple(self._pairs)

    def ordered_pairs_at(self, radius):
        if not isinstance(radius, int) or not 0 <= radius <= self.index.dimension:
            raise ValueError("radius outside cube")
        return self._pairs[radius]

    def histogram(self, center):
        return self.index.histogram(center)
