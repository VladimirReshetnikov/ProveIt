"""Exact rational reference for shell updates and shell-sum queries on the cube.

Vertices are integers in [0, 2**dimension). Inputs are integers or Fractions.
Pass TensorDistanceTransform as backend for the six-bit sparse factorization.
"""

from copy import copy
from fractions import Fraction
from math import comb


def interpolation_rows(dimension):
    """Row h extracts [z**h] from evaluations at z=0,...,dimension."""
    rows = [[Fraction(0) for _ in range(dimension + 1)]
            for _ in range(dimension + 1)]
    for node in range(dimension + 1):
        polynomial = [1]
        denominator = 1
        for other in range(dimension + 1):
            if other == node:
                continue
            product = [0] * (len(polynomial) + 1)
            for power, coefficient in enumerate(polynomial):
                product[power] -= other * coefficient
                product[power + 1] += coefficient
            polynomial = product
            denominator *= node - other
        for power, coefficient in enumerate(polynomial):
            rows[power][node] = Fraction(coefficient, denominator)
    return rows


def intersection_number(dimension, center_distance, query_radius, update_radius):
    """Vertices at prescribed distances from two centers at center_distance."""
    twice = center_distance + query_radius - update_radius
    if twice % 2:
        return 0
    flipped_different = twice // 2
    flipped_equal = query_radius - flipped_different
    if not (0 <= flipped_different <= center_distance and
            0 <= flipped_equal <= dimension - center_distance):
        return 0
    return comb(center_distance, flipped_different) * comb(
        dimension - center_distance, flipped_equal
    )


class SplitDistanceTransform:
    """Column adds and row reads in the matrix node**Hamming(row,col)."""

    def __init__(self, dimension, node):
        self.low_size = 1 << (dimension // 2)
        self.high_size = 1 << (dimension - dimension // 2)
        self.max_update_gates = self.low_size
        self.max_query_gates = self.high_size
        self.low_mask = self.low_size - 1
        self.low_kernel = [node ** i.bit_count() for i in range(self.low_size)]
        self.high_kernel = [node ** i.bit_count() for i in range(self.high_size)]
        self.middle = {}

    def empty_copy(self):
        transform = copy(self)
        transform.middle = {}
        return transform

    def add(self, center, change):
        low = center & self.low_mask
        start = center - low
        for target in range(self.low_size):
            gate = start + target
            value = self.middle.get(gate, 0) + self.low_kernel[low ^ target] * change
            if value:
                self.middle[gate] = value
            else:
                self.middle.pop(gate, None)

    def read(self, center):
        low = center & self.low_mask
        high = center // self.low_size
        return sum(self.high_kernel[high ^ source] *
                   self.middle.get(source * self.low_size + low, 0)
                   for source in range(self.high_size))


class RadialIndex:
    """A rational-valued table with additive radial updates and shell sums."""

    def __init__(self, dimension, backend=SplitDistanceTransform):
        if not isinstance(dimension, int) or dimension < 0:
            raise ValueError("dimension must be a nonnegative integer")
        self.dimension = dimension
        self.size = 1 << dimension
        radii = range(dimension + 1)
        self.channels = [[backend(dimension, node)
                          for node in radii] for _ in radii]
        self.interpolate = interpolation_rows(dimension)
        self.intersections = [
            [(s, h, count) for s in radii for h in radii
             if (count := intersection_number(dimension, h, r, s))]
            for r in radii
        ]

    def empty_copy(self):
        """Share fixed coefficients, create independent empty gate dictionaries."""
        index = copy(self)
        index.channels = [[transform.empty_copy() for transform in channels]
                          for channels in self.channels]
        return index

    def _check_center(self, center):
        if not isinstance(center, int) or not 0 <= center < self.size:
            raise ValueError("vertex outside cube")

    def add_profile(self, center, profile):
        """Add profile[h] to the weight of each vertex h steps from center."""
        self._check_center(center)
        profile = tuple(profile)
        if len(profile) != self.dimension + 1:
            raise ValueError("profile needs dimension + 1 entries")
        if any(not isinstance(value, (int, Fraction)) for value in profile):
            raise TypeError("weights must be integers or fractions")
        for change, channels in zip(profile, self.channels):
            if change:
                for transform in channels:
                    transform.add(center, change)

    def add_point(self, center, change):
        self.add_profile(center, (change,) + (0,) * self.dimension)

    def histogram(self, center):
        """Return exact total table weights at radii 0,...,dimension."""
        self._check_center(center)
        by_distance = []
        for channels in self.channels:
            evaluations = [transform.read(center) for transform in channels]
            coefficients = [sum(weight * value for weight, value in
                                zip(row, evaluations)) for row in self.interpolate]
            by_distance.append(coefficients)
        return [sum(count * by_distance[s][h] for s, h, count in terms)
                for terms in self.intersections]

    def weight(self, center):
        return self.histogram(center)[0]
