#!/usr/bin/env python3
"""Exact, solver-independent certificate verifier. Python 3.9+, stdlib only."""
from collections import defaultdict
from fractions import Fraction as Q
from pathlib import Path
import json


def require(condition, message):
    if not condition:
        raise ValueError(message)


def slots(kind, cutoff):
    if kind == 'odd':
        return Q(1, 2), [Q(h) for h in range(1, cutoff+1, 2)]
    r = Q(kind)
    require(1 < r < 3, 'invalid three-point ratio')
    z = []
    k = 0
    while 1+k*(1+r) <= cutoff:
        z.extend(u+k*(1+r) for u in (Q(1), r) if u+k*(1+r) <= cutoff)
        k += 1
    require(len(z) == len(set(z)), 'duplicate slots')
    return 2/(1+r), z


def verify(path):
    data = json.loads(Path(path).read_text())
    Y, D = data['cutoff'], data['denominator']
    require(type(Y) is int and Y == 64, 'unexpected cutoff')
    require(type(D) is int and D > 0, 'invalid denominator')
    events = defaultdict(Q)
    floor_events = defaultdict(Q)
    cost = Q(0)
    ratios = set()
    for kind, a, b, num in data['rows']:
        a, b = Q(a), Q(b)
        require(1 <= a < b <= 5, 'base interval outside [1,5]')
        require(type(num) is int and num > 0, 'invalid density')
        f = Q(num, D)
        c, zeros = slots(kind, Y)
        ratios.add(kind)
        # Convexity of 1/y: the trapezoid overestimates its integral.
        cost += c*f*(b-a)*(1/a+1/b)/2
        for z in zeros:
            lo, hi = z*a, min(z*b, Q(Y))
            if lo < hi:
                events[lo] += f/z
                events[hi] -= f/z
        if kind == 'odd':
            lo, hi = a, min(b, Q(3))
            if lo < hi:
                floor_events[lo] += f
                floor_events[hi] -= f
    # Exact coverage on [1,Y) with half-open intervals.  Demand is decreasing.
    events[Q(1)] += 0
    events[Q(Y)] += 0
    xs = sorted(events)
    require(xs[0] == 1 and xs[-1] == Y, 'wrong coverage endpoints')
    cur = Q(0)
    min_square_ratio = None
    for x in xs[:-1]:
        cur += events[x]
        ratio = 4*x*cur*cur
        require(cur >= 0 and ratio >= 1, f'coverage failed at {x}: {float(ratio)}')
        min_square_ratio = ratio if min_square_ratio is None else min(ratio, min_square_ratio)
    require(cur+events[xs[-1]] == 0, 'unbalanced coverage events')
    # Tail floor on the odd blocks. For y>=64, at least y/3-1 odd integers
    # satisfy y/3<h<=y, each contributing at least (1/5)/y.
    floor_events[Q(1)] += 0
    floor_events[Q(3)] += 0
    xs_floor = sorted(floor_events)
    cur = Q(0)
    for x in xs_floor[:-1]:
        cur += floor_events[x]
        require(cur >= Q(1,5), f'odd floor fails at {x}')
    require(cur+floor_events[xs_floor[-1]] == 0, 'unbalanced floor events')
    require(Q(1,5)*(Q(1,3)-Q(1,Y)) >= Q(1,16), 'tail bound fails')
    claimed = Q(23621, 100000)
    require(cost < claimed, f'cost exceeds claimed bound: {float(cost)}')
    # Exact rational decimal bracket for the cost, for human readers.
    scale = 10**12
    low = (cost*scale).numerator//(cost*scale).denominator
    print('Certificate rows:', len(data['rows']))
    print('Block types:', len(ratios))
    print('Coverage intervals:', len(xs)-1)
    print('Odd-floor intervals:', len(xs_floor)-1)
    print('All inequalities checked using exact fractions (no LP solver).')
    print(f'Cost bracket: [{low}/{scale}, {low+1}/{scale})')
    print('Cost (decimal for display):', format(float(cost), '.12f'))
    print('Smallest squared coverage ratio (display):', format(float(min_square_ratio), '.12f'))
    print('Proved bound:', claimed, '=', float(claimed))
    print('PASS')

if __name__ == '__main__':
    verify(Path(__file__).with_name('certificate.json'))
