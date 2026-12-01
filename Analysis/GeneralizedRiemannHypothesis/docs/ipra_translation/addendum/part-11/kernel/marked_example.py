"""Literal finite examples of the marked cofactor transfer (Python standard library)."""

def coefficients(word, p, length):
    return [(word // p**i) % p for i in range(length)]


def monic(word, p, degree):
    return coefficients(word, p, degree) + [1]


def encode(values, base):
    return sum(coefficient * base**i for i, coefficient in enumerate(values))


def product(left, right, modulus):
    result = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            result[i+j] = (result[i+j] + a*b) % modulus
    return result


def quotient_word(p, degree, poly, factor_degree, factor_word):
    factor = monic(factor_word, p, factor_degree)
    target = monic(poly, p, degree)
    solutions = [q for q in range(p**(degree-factor_degree))
                 if product(factor, monic(q, p, degree-factor_degree), p) == target]
    assert len(solutions) <= 1  # monic long division
    return solutions[0] if solutions else None


def modulus_and_horizon(p, D):
    K = 3*(D+1)
    E, F = K*p*p, (K*p)**2
    return p+2*E+3*F+3*p*F+5, K


def check_success():
    p = 3
    G, H, S = [1, 1], [1, 0, 1], [2, 1]
    U, V = [2, 1], [2]
    dividend = product(G, product(H, S, p), p)
    D, f, e = len(dividend)-1, len(G)-1, len(H)-1
    a, b, c = encode(G[:-1], p), encode(H[:-1], p), encode(dividend[:-1], p)
    Rword = quotient_word(p, D, c, f, a)
    Wword = quotient_word(p, D, c, e, b)
    assert Rword is not None and Wword is not None
    B, K = modulus_and_horizon(p, D)
    u, v, g, h = (encode(values, B) for values in [U, V, G, H])
    r = encode(monic(Rword, p, D-f), B)
    w = encode(monic(Wword, p, D-e), B)
    def residue(x):
        return [z % p for z in coefficients(x, B, K)]
    assert residue(u*g+v*h) == [1] + [0]*(K-1)
    assert residue(g*r) == residue(h*w)
    assert quotient_word(p, D-f, Rword, e, b) == encode(S[:-1], p)
    print(f"p={p}, D={D}, target lower word={c}, K={K}, B={B}, residual={Rword}, alternate quotient={Wword}")
    print(f"U={U}, V={V}, all {K} Bezout and common-dividend columns verified; residual quotient={encode(S[:-1],p)}")


def check_nonunit():
    p, D = 8, 2
    g, h, c = 7, 5, 7
    r, w = quotient_word(p, D, c, 1, g), quotient_word(p, D, c, 1, h)
    assert r == 1 and w == 3 and quotient_word(p, 1, r, 1, h) is None
    # Substituting X=1 modulo 2 sends G,H to zero; it rules out any Bezout row.
    assert (1+g) % 2 == (1+h) % 2 == 0
    print("p=8: X-1 and X-3 both divide X^2-1, residual X+1 rejects X-3; no Bezout row (X=1 modulo 2).")


if __name__ == "__main__":
    check_success()
    check_nonunit()
