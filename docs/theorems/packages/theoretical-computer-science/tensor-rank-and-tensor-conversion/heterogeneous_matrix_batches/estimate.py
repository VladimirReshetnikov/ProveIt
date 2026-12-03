#!/usr/bin/env python3
"""Conditional rank estimator from the exact asymptotic sum formula.

Returns a certified interval for log(rank), with width at most delta/2.
Certification uses exact rational grid points and Python Decimal's
correctly-rounded ln and exp, enclosed by adjacent representable numbers.
Does NOT compute a bilinear circuit or verify the imported theorem.
"""
from decimal import (Decimal, Context, ROUND_HALF_EVEN, ROUND_FLOOR,
                     ROUND_CEILING)
from fractions import Fraction as Q
from math import isqrt
import argparse
import json


def price(v):
    kappa = 1 / (sum(1/x for x in v)-1)
    return tuple(kappa/x for x in v)


def price_grid(M):
    if M < 3:
        raise ValueError('grid denominator must be >=3')
    for i in range(3):
        yield tuple(Q(int(i == j)) for j in range(3))
    for i in range(1, M-1):
        for j in range(1, M-i):
            k = M-i-j
            yield price((Q(i,M), Q(j,M), Q(k,M)))


def ceil_sqrt(q):
    q = Q(q)
    k = isqrt(q.numerator // q.denominator)
    return k if k*k == q else k+1


class Encloser:
    def __init__(self, prec):
        self.near = Context(prec=prec, rounding=ROUND_HALF_EVEN)
        self.down = Context(prec=prec, rounding=ROUND_FLOOR)
        self.up = Context(prec=prec, rounding=ROUND_CEILING)

    @staticmethod
    def rational(q, ctx):
        q = Q(q)
        return ctx.divide(Decimal(q.numerator), Decimal(q.denominator))

    def ln(self, d):
        if d == 1:
            return Decimal(0), Decimal(0)
        y = self.near.ln(d)
        return self.near.next_minus(y), self.near.next_plus(y)

    def exp(self, d):
        if d == 0:
            return Decimal(1), Decimal(1)
        y = self.near.exp(d)
        return max(Decimal(0), self.near.next_minus(y)), self.near.next_plus(y)

    def block_logs(self, blocks):
        output = []
        for A,B,C,*extra in blocks:
            mult = extra[0] if extra else 1
            logs = [tuple(map(Q,self.ln(Decimal(x)))) for x in (A,B,C)]
            lower = tuple(logs[j][0]+logs[k][0] for j,k in ((0,1),(1,2),(2,0)))
            upper = tuple(logs[j][1]+logs[k][1] for j,k in ((0,1),(1,2),(2,0)))
            ml,mh = map(Q,self.ln(Decimal(mult)))
            output.append((lower,upper,ml,mh))
        return output

    def logsum(self, a, data):
        lower = [sum(x*y for x,y in zip(a,lo))+ml for lo,hi,ml,mh in data]
        upper = [sum(x*y for x,y in zip(a,hi))+mh for lo,hi,ml,mh in data]
        shift = max(upper)
        sl = sh = Decimal(0)
        for l,h in zip(lower,upper):
            d = self.rational(l-shift,self.down)
            u = self.rational(h-shift,self.up)
            sl = self.down.add(sl,self.exp(d)[0])
            sh = self.up.add(sh,self.exp(u)[1])
        if sl <= 0:
            raise ArithmeticError('increase precision')
        lo = self.down.add(self.rational(shift,self.down),self.ln(sl)[0])
        hi = self.up.add(self.rational(shift,self.up),self.ln(sh)[1])
        return lo,hi


def estimate(blocks, delta=Q(1,2)):
    """blocks: list of [A,B,C] or [A,B,C,multiplicity], positive integers.
    delta: rational in (0,1]. Output interval is conditional on Assumption S.
    """
    delta = Q(delta)
    if not blocks or not 0 < delta <= 1:
        raise ValueError('nonempty list and 0 < delta <= 1 required')
    for b in blocks:
        if len(b) not in (3,4) or any(type(x) is not int or x<1 for x in b):
            raise ValueError('each block needs 3 or 4 positive integers')
    B = max(x.bit_length() for b in blocks for x in b[:3])
    L0 = 3*B
    eta = delta/16
    M = max(3,ceil_sqrt(18*L0/eta))
    prec = max(32, len(str(delta.denominator))+len(str(B))+12)
    while True:
        calc = Encloser(prec)
        data = calc.block_logs(blocks)
        try:
            lo = hi = Decimal('-Infinity')
            for a in price_grid(M):
                l,h = calc.logsum(a,data)
                lo,hi = max(lo,l),max(hi,h)
            hi = calc.up.add(hi,calc.rational(eta,calc.up))
            if Q(hi)-Q(lo) <= delta/2:
                return {'log_lower':str(lo), 'log_upper':str(hi),
                        'relative_factor_at_most': '1 + '+str(delta),
                        'grid_denominator':M,
                        'number_of_tests':3+(M-1)*(M-2)//2,
                        'decimal_precision':prec, 'L0':L0}
        except ArithmeticError:
            pass
        prec *= 2


if __name__ == '__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--blocks',default='[[2,2,2],[4,2,4],[2,4,4]]',
                   help='JSON list of triples or quadruples')
    p.add_argument('--delta',default='1/2',help='rational relative tolerance')
    args=p.parse_args()
    print(json.dumps(estimate(json.loads(args.blocks),Q(args.delta)),indent=2))
