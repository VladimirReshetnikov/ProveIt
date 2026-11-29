#!/usr/bin/env python3
"""Exact rational checks of the jet-content argument on formal logarithms."""
from fractions import Fraction as F
from math import comb, factorial
import json


def valuation(a, p):
    def order(k):
        answer = 0
        while k % p == 0:
            k //= p
            answer += 1
        return answer
    return order(abs(a.numerator)) - order(a.denominator)


def product(x, y, limit):
    result = {}
    for i, a in x.items():
        for j, b in y.items():
            if i+j <= limit:
                result[i+j] = result.get(i+j, F(0)) + a*b
    return {i: a for i, a in result.items() if a}


def honda(p, height, bound):
    # The logarithm is L(U)=sum U^(q^j)/p^j.  Lagrange inversion
    # gives [z^n]T(z)^k = (k/n)[u^(n-k)](u/L(u))^n.
    q = p**height
    perturbation = {}
    j = 1
    while q**j <= bound:
        perturbation[q**j-1] = F(1, p**j)
        j += 1
    powers = [{0: F(1)}]
    while powers[-1]:
        powers.append(product(powers[-1], perturbation, bound))
    rho, gamma = F(1,q-1), F(1,p-1)-F(1,q-1)
    delta = [F(0)]
    envelope_hits = envelope_misses = 0
    tested_rows = 0
    tested_powers = 0
    for n in range(1,bound+1):
        coeffs = {}
        for j, power in enumerate(powers):
            weight = (-1)**j * comb(n+j-1,j)
            for i, a in power.items():
                if i<n:
                    coeffs[i] = coeffs.get(i, F(0)) + weight * a
        derivatives = {n-i: factorial(n-1)*(n-i)*c for i,c in coeffs.items() if c}
        delta.append(min(valuation(x,p) for x in derivatives.values()))
        assert delta[n] <= gamma*n
        least = 1 + (n-1) % (q-1)
        digits, quotient = [], n
        while quotient:
            quotient, digit = divmod(quotient,q)
            digits.append(digit)
        assert delta[n] >= (n-sum(digits))*gamma
        expected = False
        if sum(digits) == least:
            mult = factorial(least)
            for digit in digits:
                mult //= factorial(digit)
            expected = mult % p != 0
        lower = valuation(F(factorial(n)),p)-(n-least)*rho
        assert delta[n] >= lower and (delta[n] == lower) == expected
        if expected:
            assert valuation(derivatives[least],p) == lower
            envelope_hits += 1
        else:
            envelope_misses += 1
        t = n
        while t % q == 0:
            t //= q
        if 1 <= t < q:
            exact = valuation(F(factorial(n)),p)-(n-t)*rho
            assert delta[n] == exact == valuation(derivatives[t],p)
            tested_rows += 1
            tested_powers += int(t == 1)
    pairs = 0
    for m in range(1,bound):
        for n in range(1,bound+1-m):
            assert delta[m+n] >= delta[m] + delta[n]
            pairs += 1
    return dict(p=p, q=q, order_bound=bound, optimal_rows=tested_rows,
                lower_envelope_hits=envelope_hits, lower_envelope_misses=envelope_misses,
                exact_q_powers=tested_powers, superadditive_pairs=pairs,
                example={str(n):str(delta[n]) for n in (9,11,12,18,81) if n<=bound})


def first_return(q,n):
    residues = {}
    residue = 1 % n
    for j in range(n+1):
        if residue in residues:
            i = residues[residue]
            r, Q = q**i, q**j
            assert (Q-r) % n == 0 and (Q-r)//n >= 1
            return i,j
        residues[residue] = j
        residue = residue*q % n
    raise AssertionError("pigeonhole principle")


if __name__ == "__main__":
    examples = [honda(p,f,84) for p,f in ((2,1),(2,2),(3,1),(3,2),(5,2))]
    pairs = [(q,n) for q in (2,3,4,5,7,9,25,49) for n in range(1,201)]
    for q,n in pairs:
        first_return(q,n)
    print(json.dumps(dict(honda_logarithms=examples, return_certificates=len(pairs),
                          model="unramified Honda logarithms over the rationals"),indent=2))
