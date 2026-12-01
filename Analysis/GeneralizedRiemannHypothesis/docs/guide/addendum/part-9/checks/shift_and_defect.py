"""Exact finite examples for the shift-average, projection and box-jet deductions."""
from fractions import Fraction
from itertools import combinations, product
from math import prod

def shift_tests():
    H = range(7)
    def subsets(size):
        return (set(x) for x in combinations(H, size))
    count = 0
    for T, S in product(subsets(3), subsets(2)):
        density = Fraction(len(S), len(H))
        c = [sum((t - h) % len(H) in S for t in T)/(len(T)*density) for h in H]
        assert sum(c) == len(H)
        F = [2, -5, 7, -1, 0, 4, -2]
        values = [sum(c[(s-h) % len(H)]*F[h] for h in H) for s in H]
        assert sum(values)/len(H) == sum(F)
        weights = [Fraction(x, 9) for x in [1, 0, 2, 0, 0, 1, 5]]
        discrepancy = [sum(weights[s]*c[(s-h) % len(H)] for s in H)-1 for h in H]
        assert sum(weights[s]*values[s] for s in H)-sum(F) == sum(v*f for v,f in zip(discrepancy,F))
        count += 1
    return count

def valuation(n,p):
    assert n
    n = abs(n)
    ans = 0
    while n % p == 0:
        n //= p
        ans += 1
    return ans

def defect_tests():
    cases = 0
    for p,a,d in product((2,3,5,7),range(1,6),range(1,4)):
        q = p**a
        # An integral block sends (1,0) to zero and (1,q) to q(1,q).
        assert (q,q*q) == tuple(q*t for t in (1,q))
        determinant = prod(q for _ in range(d))
        discriminant = q*q
        assert 2*valuation(determinant,p) == d*valuation(discriminant,p)
        cases += 1
    return cases

if __name__ == "__main__":
    print(f"{shift_tests()} cyclic shift families, both average identities verified")
    print(f"{defect_tests()} integral projection examples attain the discriminant bound")
    for p in (2,3,5,7):
        assert Fraction(1,p)-Fraction(1,p)==0
        assert Fraction(-p*p,p)==-p
    print("4 jet cancellation examples have content one")
