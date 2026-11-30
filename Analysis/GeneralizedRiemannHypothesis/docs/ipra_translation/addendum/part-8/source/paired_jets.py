"""Finite normal-form contractions and the periodic predicted-divisibility sum.

All nonzero polynomial coefficients are integers. A variable is labelled by
(embedding residue modulo N, component). All valuations use v_p(p)=1.
Run this file directly for the reproducible examples and cross-checks.
"""
from fractions import Fraction as F
from itertools import product
from math import factorial, gcd, isqrt, lcm, prod


def prime(n):
    return n >= 2 and all(n % i for i in range(2, isqrt(n) + 1))


def order(p, mod):
    assert mod >= 2 and gcd(p, mod) == 1
    x = 1
    for k in range(1, mod + 1):
        x = (x * p) % mod
        if x == 1:
            return k
    raise AssertionError("unit order beyond the modulus")


def valuation(x, p):
    if x == 0:
        raise ValueError("suppress zero before taking a valuation")
    x = abs(x)
    value = 0
    while x % p == 0:
        x //= p
        value += 1
    return value


def add(poly, key, value):
    value += poly.get(key, 0)
    if value:
        poly[key] = value
    else:
        poly.pop(key, None)


def mul(a, b):
    result = {}
    for u, x in a.items():
        for v, y in b.items():
            add(result, tuple(i+j for i, j in zip(u, v)), x*y)
    return result


def power(poly, n, unit):
    result = unit
    for _ in range(n):
        result = mul(result, poly)
    return result


def live_generators(p, mod, variables, degree, ramified):
    indices = {v: i for i, v in enumerate(variables)}
    assert len(indices) == len(variables)
    unit = {(0,)*len(variables): 1}
    e, pe = 0, 1
    while pe + 1 <= degree:
        if ramified or e % 2:
            gamma = {}
            for i, (place, component) in enumerate(variables):
                partner = ((-pe * place) % mod, component)
                j = indices.get(partner)
                if j is not None:
                    exponent = [0]*len(variables)
                    exponent[i] += pe
                    exponent[j] += 1
                    add(gamma, tuple(exponent), 1)
            pj = 1
            while gamma and pj * (pe + 1) <= degree:
                yield (pj*(pe+1), power(gamma, pj, unit))
                pj *= p
        e += 1
        pe *= p


def sharp_bound(p, mod, variables, operator, ramified=False):
    assert prime(p) and gcd(p, mod) == 1
    assert all(0 <= a < mod and gcd(a, mod) == 1 for a, _ in variables)
    assert operator and all(len(a) == len(variables) and min(a) >= 0
                            for a in operator)
    (degree,) = {sum(alpha) for alpha in operator}
    rho = F(1, 2*(p-1) if ramified else p*p-1)
    vc = (p+1)*rho-1
    gens = list(live_generators(p, mod, variables, degree, ramified))
    unit = {(0,)*len(variables): 1}
    best = None
    for k in product(*(range(1+degree//d) for d, _ in gens)):
        if sum(n*d for n, (d, _) in zip(k, gens)) > degree:
            continue
        monomials = unit
        for n, (_, generator) in zip(k, gens):
            monomials = mul(monomials, power(generator, n, unit))
        coefficients = {}
        for alpha, coeff in operator.items():
            derivative = coeff * prod(factorial(a) for a in alpha)
            for powers, weight in monomials.items():
                remainder = tuple(a-b for a,b in zip(alpha,powers))
                if min(remainder) >= 0:
                    add(coefficients, remainder, derivative*weight)
        scalar = -degree*rho + sum(k)*vc - sum(valuation(factorial(i),p) for i in k)
        for val in coefficients.values():
            estimate = scalar + valuation(val,p)
            best = estimate if best is None else min(best, estimate)
    return best  # None denotes an identically zero operator


def predicted(p, mod, rows, ramified=False):
    """Rows at a place are (height-one columns, low columns, low boxes).
    For efficiency this exact evaluator uses the optimistic tail period
    tested on the sparse rows themselves after stabilisation.
    """
    assert prime(p) and gcd(p, mod) == 1
    assert all(0 < t < mod and gcd(t, mod) == 1 for t in rows)
    assert all(len(row) == 3 and min(row) >= 0 for row in rows.values())
    zero = (0,0,0)
    def partner(t, multiplier):
        return rows.get((-t*multiplier)%mod,zero)
    def active(e):
        return ramified or e%2 == 1
    def main_term(e, power_p):
        if not active(e):
            return F(0)
        total = F(0)
        for t,(a,c,b) in rows.items():
            at,ct,bt = partner(t, power_p % mod)
            total += max(0,F(a,power_p)-at-ct) + max(0,F(b,power_p)-bt) - F(c,power_p)
        return total
    def stable_coefficient(e, multiplier):
        if not active(e):
            return 0
        coeff = 0
        for t,(a,c,b) in rows.items():
            at,ct,bt = partner(t, multiplier)
            coeff += a*(at+ct == 0) + b*(bt == 0) - c
        return coeff
    threshold = max((max(row[0],row[2]) for row in rows.values()),default=0)
    e,power_p = 1,p
    head = F(0)
    while power_p <= threshold:
        head += main_term(e,power_p)
        power_p *= p
        e += 1
    period = lcm(order(p,mod), 1 if ramified else 2)
    multiplier = pow(p,e,mod)
    cycle = []
    for j in range(period):
        cycle.append(stable_coefficient(e+j,multiplier))
        multiplier = multiplier*p%mod
    # Use a shorter period only when equality has been verified over a full cycle.
    period = next(j for j in range(1,period+1) if period%j == 0
                  and all(b == cycle[i%j] for i,b in enumerate(cycle)))
    numerator = sum(c*p**(period-1-i) for i,c in enumerate(cycle[:period]))
    tail = F(p*numerator, power_p*(p**period-1))
    correction = 0
    if ramified:
        for t,(a,c,b) in rows.items():
            at,ct,bt = partner(t,1)
            correction += min(a,at+ct) + c + min(b,bt)
    return (head+tail) * (F(1,2) if ramified else 1) - F(correction,2)


def one_layer_membership(p, offsets):
    """Exact shared lambda test for scaled coefficients c*t_i in degree p+1.

    Mark O = Z_p[pi] with pi^(p^2-1)=p. Each t_i is an integral
    polynomial in pi, listed in ascending powers strictly below p^2-1.
    Return one witness or None. At this degree no second power of the
    exponential and no other inert generator can occur.
    """
    e = p*p - 1
    cutoff = e-(p+1)
    assert offsets and all(len(row) <= e for row in offsets)
    witness = tuple(offsets[0]) + (0,)*(e-len(offsets[0]))
    for row in offsets:
        padded = tuple(row) + (0,)*(e-len(row))
        for i, (a,b) in enumerate(zip(witness,padded)):
            if a != b and i+e*valuation(a-b,p) < cutoff:
                return None
    return witness


def tests():
    q,d,p = 18480,138599,13
    assert prime(d) and d%q == q//2-1 and pow(p,(d-1)//2,d) == d-1
    mod = q*3**5*2  # tower level s=1
    t,u = 1,(-p)%mod
    x,y = (t,0),(u,0)
    rho = F(1,p*p-1)
    assert sharp_bound(p,mod,[x],{(p+1,):1}) == 1-(p+1)*rho
    assert sharp_bound(p,mod,[x,y],{(p,1):1}) == 0
    together = sharp_bound(p,mod,[x,y,(t,1),(u,1)],{(p,1,0,0):1,(0,0,p,1):-1})
    assert together == 1-(p+1)*rho
    h = 2*p*p+5*p+8
    assert sharp_bound(p,mod,[x],{(h,):1}) == F(p*h,p*p-1)-F(2+5+8,p-1)
    assert predicted(p,mod,{t:(h,0,0)}) == F(h*p,p*p-1)
    print(f"Actual tower Q={q}, d={d}, s=1, q1={mod}, inert p={p}")
    print(f"p+1 pure, mixed and antisymmetric valuations: {1-(p+1)*rho}, 0, {together}")
    print(f"h={h}: exact pure valuation {valuation(factorial(h),p)-h*rho}, source main gain {F(h*p,p*p-1)}")
    # Through degree 14 a common lambda is required for both components.
    assert one_layer_membership(p, [(1,), (14,)]) is not None
    assert one_layer_membership(p, [(1,), (2,)]) is None
    for j in (153,154):
        offset = [1]+[0]*(j-1)+[1]
        assert (one_layer_membership(p, [(1,), offset]) is not None) == (j >= 154)
    print("Common normal-form coefficient at degree 14: precision pi^154; pi^153 fails, pi^154 passes.")
    # Ramified e=0 has both orientations. A cross term receives coefficient 2.
    assert sharp_bound(7,8,[(1,0),(7,0)],{(1,1):1},ramified=True) == F(-1,2)
    # Independently compare partial sums with an explicit geometric absolute tail.
    for p,mod,ram in [(3,8,False),(7,8,True),(5,24,False),(13,56,False)]:
        for a in range(3):
            for l in range(3):
                rows = {1:(a,1,2),mod-1:(1,0,l)}
                total = F(0)
                bound = sum(aa+c+b for aa,c,b in rows.values())
                for e in range(1,41):
                    if ram or e%2:
                        for t,(aa,c,b) in rows.items():
                            at,ct,bt = rows.get((-p**e*t)%mod,(0,0,0))
                            total += max(0,F(aa,p**e)-at-ct)+max(0,F(b,p**e)-bt)-F(c,p**e)
                if ram:
                    total /= 2
                    for t,(aa,c,b) in rows.items():
                        at,ct,bt = rows.get(-t%mod,(0,0,0))
                        total -= F(min(aa,at+ct)+c+min(b,bt),2)
                assert abs(total-predicted(p,mod,rows,ram)) <= F(bound,p**40*(p-1))
    print("36 periodic-tail values meet an independent 40-term enclosure; ramified contraction passed.")


if __name__ == "__main__":
    tests()
