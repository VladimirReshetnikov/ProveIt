"""Reference wrapper for product-space annealing.

This file implements the reduction, not the imported general sampler.
The theorem uses exact real arithmetic and exact value-gradient replies.
Python floating-point execution is an illustrative numerical realization;
it does not by itself inherit a finite-precision error theorem.

A sampler callback receives one value-gradient oracle in dimension d*m.
Its REQUIRED mathematical contract is that the joint output law is within
total variation 1/10 of that oracle's Gibbs law. Marginal guarantees do not
suffice. If supplied, sampler_query_cap is a cap on lifted oracle calls.
Every lifted call is expanded into, and charged as, original oracle calls.
"""

from __future__ import annotations

import math
import random
import statistics
from dataclasses import dataclass
from fractions import Fraction
from typing import Any, Callable, Protocol, Sequence


Point = Sequence[Any]
OracleReply = tuple[Any, Sequence[Any]]
ValueGradientOracle = Callable[[Point], OracleReply]


class SamplerCallback(Protocol):
    def __call__(
        self,
        *,
        oracle: ValueGradientOracle,
        dimension: int,
        rng: random.Random,
    ) -> Sequence[Any]:
        """Return one entire joint sample; see the module-level contract."""


class QueryBudgetExceeded(RuntimeError):
    """A supplied lifted-query cap was exceeded before another base call."""


class CountingOracle:
    """Count original value-gradient calls, with dimension validation."""

    def __init__(self, oracle: ValueGradientOracle, dimension: int):
        if dimension < 1:
            raise ValueError("dimension must be positive")
        self.oracle = oracle
        self.dimension = dimension
        self.queries = 0

    def __call__(self, point: Point) -> OracleReply:
        if len(point) != self.dimension:
            raise ValueError("original oracle received an incorrect dimension")
        self.queries += 1
        value, gradient = self.oracle(tuple(point))
        if len(gradient) != self.dimension:
            raise ValueError("original oracle returned an incorrect gradient dimension")
        return value, tuple(gradient)


class ProductOracle:
    """The exact algebraic wrapper W=sum_i[(1-t_i)q+t_i V].

    Fractions are used for the grid and the factor 1/2. If the caller uses
    rational points and a rational-valued quadratic oracle, this wrapper's
    value and gradient arithmetic is exact. The sampler in the theorem
    uses general real points, for which Python numbers are only models.

    The Gaussian block i=0 requires no original oracle query. Therefore
    each successful lifted call costs exactly stages-1 original calls.
    """

    def __init__(
        self,
        original: CountingOracle,
        stages: int,
        query_cap: int | None = None,
    ):
        if stages < 1:
            raise ValueError("stages must be positive")
        if query_cap is not None and query_cap < 0:
            raise ValueError("query cap must be nonnegative")
        self.original = original
        self.stages = stages
        self.block_dimension = original.dimension
        self.dimension = self.block_dimension * stages
        self.query_cap = query_cap
        self.queries = 0

    def __call__(self, point: Point) -> OracleReply:
        if len(point) != self.dimension:
            raise ValueError("lifted oracle received an incorrect dimension")
        if self.query_cap is not None and self.queries >= self.query_cap:
            raise QueryBudgetExceeded("sampler exceeded its lifted oracle query cap")
        self.queries += 1
        value: Any = 0
        gradient: list[Any] = []
        d = self.block_dimension
        for i in range(self.stages):
            x = tuple(point[i * d : (i + 1) * d])
            quadratic = Fraction(1, 2) * sum(z * z for z in x)
            if i == 0:
                value += quadratic
                gradient.extend(x)
                continue
            potential, derivative = self.original(x)
            t = Fraction(i, self.stages)
            value += (1 - t) * quadratic + t * potential
            gradient.extend((1 - t) * z + t * g for z, g in zip(x, derivative))
        return value, tuple(gradient)


def stage_count(dimension: int, epsilon: float | Fraction) -> int:
    """Return ceil(32*d/epsilon**2), without rounding the integer ceiling."""
    if dimension < 2:
        raise ValueError("the imported sampler's stated class has dimension at least two")
    e = epsilon if isinstance(epsilon, Fraction) else Fraction(epsilon)
    if not 0 < e <= Fraction(1, 2):
        raise ValueError("epsilon must belong to (0, 1/2]")
    ratio = Fraction(32 * dimension, 1) / (e * e)
    return (ratio.numerator + ratio.denominator - 1) // ratio.denominator


def curvature_stage_count(
    dimension: int,
    epsilon: float | Fraction,
    beta: float | Fraction = 1,
) -> int:
    """max(1,ceil(64*beta^2*d/epsilon^2)) for Hess V <= (1+beta)I."""
    if dimension < 2:
        raise ValueError("dimension must be at least two")
    e = epsilon if isinstance(epsilon, Fraction) else Fraction(epsilon)
    b = beta if isinstance(beta, Fraction) else Fraction(beta)
    if not 0 < e <= Fraction(1, 2):
        raise ValueError("epsilon must belong to (0, 1/2]")
    if not 0 < b <= 1:
        raise ValueError("beta must belong to (0, 1]")
    ratio = Fraction(64 * dimension, 1) * b*b / (e*e)
    return max(1, (ratio.numerator + ratio.denominator - 1) // ratio.denominator)


def repetitions_for_confidence(delta: float) -> int:
    """A sufficient odd repetition count for the stated Hoeffding bound."""
    if not 0 < delta < 0.5:
        raise ValueError("delta must belong to (0, 1/2)")
    repeats = max(1, math.ceil((50.0 / 9.0) * math.log(1.0 / delta)))
    return repeats if repeats % 2 else repeats + 1


@dataclass(frozen=True)
class EstimateResult:
    log_estimate: float
    log_estimates: tuple[float, ...]
    stages: int
    lifted_dimension: int
    original_queries: int
    lifted_queries_per_run: tuple[int, ...]
    exact_query_accounting: int
    failure_bound_if_contract_holds: float


def estimate_log_normalizer(
    oracle: ValueGradientOracle,
    dimension: int,
    epsilon: float | Fraction,
    sampler: SamplerCallback,
    *,
    beta: float | Fraction = 1,
    schedule: str = "curvature",
    delta: float | None = None,
    rng: random.Random | None = None,
    sampler_query_cap: int | None = None,
) -> EstimateResult:
    """Run the reduction and return a numerically stable log estimate.

    Preconditions in the mathematical theorem:
      * V is C^2, V(0)=0, grad V(0)=0, I <= Hess V <= (1+beta)I;
      * every oracle reply is exact;
      * sampler has the whole-output TV <= 1/10 contract stated above;
      * separate callback invocations use independent randomness.

    The wrapper does not test these infinite-dimensional promises. With
    delta omitted, it makes one callback call. With delta supplied, it
    uses independent repetitions and returns their median log estimate.

    No general source sampler is included in this package. A callback for
    a special known family can be used to exercise the reduction. Such a
    demonstration does not verify the imported sampler or its complexity.
    """
    beta_fraction = beta if isinstance(beta, Fraction) else Fraction(beta)
    if not 0 < beta_fraction <= 1:
        raise ValueError("beta must belong to (0, 1]")
    if schedule == "curvature":
        m = curvature_stage_count(dimension, epsilon, beta)
    elif schedule == "elementary":
        m = stage_count(dimension, epsilon)
    else:
        raise ValueError("schedule must be 'curvature' or 'elementary'")
    repeats = 1 if delta is None else repetitions_for_confidence(delta)
    source_rng = rng if rng is not None else random.Random()
    counted = CountingOracle(oracle, dimension)
    log_estimates: list[float] = []
    lifted_counts: list[int] = []
    for _ in range(repeats):
        lifted = ProductOracle(counted, m, sampler_query_cap)
        sample = tuple(
            sampler(oracle=lifted, dimension=dimension * m, rng=source_rng)
        )
        if len(sample) != dimension * m:
            raise ValueError("sampler returned an incorrect output dimension")
        perturbations: list[float] = []
        for i in range(m):
            x = sample[i * dimension : (i + 1) * dimension]
            potential, _ = counted(x)
            quadratic = Fraction(1, 2) * sum(z * z for z in x)
            perturbations.append(float(potential - quadratic))
        log_estimates.append(
            0.5 * dimension * math.log(2.0 * math.pi)
            - math.fsum(perturbations) / m
        )
        lifted_counts.append(lifted.queries)

    accounted = (m - 1) * sum(lifted_counts) + m * repeats
    if counted.queries != accounted:
        raise AssertionError("original oracle accounting failed")
    # 1/32 ideal failure + 1/10 joint-TV error; repetitions also satisfy
    # the looser single-run 1/5 bound used for the Hoeffding estimate.
    failure_bound = min(21.0 / 160.0, math.exp(-9.0 * repeats / 50.0))
    return EstimateResult(
        log_estimate=statistics.median(log_estimates),
        log_estimates=tuple(log_estimates),
        stages=m,
        lifted_dimension=dimension * m,
        original_queries=counted.queries,
        lifted_queries_per_run=tuple(lifted_counts),
        exact_query_accounting=accounted,
        failure_bound_if_contract_holds=failure_bound,
    )


@dataclass(frozen=True)
class ImportanceResult:
    log_estimate: float
    log_estimates: tuple[float, ...]
    samples_per_run: int
    original_queries: int
    failure_bound_under_exact_arithmetic: float


def direct_gaussian_importance(
    oracle: ValueGradientOracle,
    dimension: int,
    epsilon: float | Fraction,
    beta: float | Fraction,
    *,
    delta: float | None = None,
    rng: random.Random | None = None,
) -> ImportanceResult:
    """Direct Gaussian importance sampling when beta^2*d <= 1.

    No imported sampler is used. For the promised curvature class,
    H=V-|x|^2/2 and G~N(0,I), the weight exp(-H(G)) has relative
    variance <= exp(beta^2*d)-1 <= 2*beta^2*d. Averaging
    R=max(1,ceil(64*beta^2*d/epsilon^2)) weights gives ideal failure
    probability <=1/32. This Python routine uses floating-point Gaussians
    and arithmetic; the theorem is about exact-real execution.
    """
    b = beta if isinstance(beta, Fraction) else Fraction(beta)
    if b*b*dimension > 1:
        raise ValueError("direct importance guarantee requires beta^2*d <= 1")
    samples = curvature_stage_count(dimension, epsilon, b)
    repeats = 1 if delta is None else repetitions_for_confidence(delta)
    source_rng = rng if rng is not None else random.Random()
    counted = CountingOracle(oracle, dimension)
    estimates = []
    for _ in range(repeats):
        log_weights = []
        for _ in range(samples):
            x = tuple(source_rng.gauss(0.0, 1.0) for _ in range(dimension))
            potential, _ = counted(x)
            quadratic = 0.5*math.fsum(z*z for z in x)
            log_weights.append(float(quadratic-potential))
        maximum = max(log_weights)
        log_mean_weight = (
            maximum + math.log(math.fsum(math.exp(w-maximum) for w in log_weights))
            - math.log(samples)
        )
        estimates.append(0.5*dimension*math.log(2.0*math.pi)+log_mean_weight)
    assert counted.queries == samples*repeats
    return ImportanceResult(
        log_estimate=statistics.median(estimates),
        log_estimates=tuple(estimates),
        samples_per_run=samples,
        original_queries=counted.queries,
        failure_bound_under_exact_arithmetic=min(1.0/32.0, math.exp(-9.0*repeats/50.0)),
    )
