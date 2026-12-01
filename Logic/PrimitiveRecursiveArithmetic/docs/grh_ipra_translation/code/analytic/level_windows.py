"""Exact threshold components and finite searches in dyadic log windows."""
from math import factorial, isqrt


def prime(x):
    return x >= 2 and all(x % d for d in range(2, isqrt(x) + 1))


def interval_prime(q, j, length):
    lower, upper = 2**j, 2**(j+length)
    k = lower // q
    for p in range(1+k*q, upper+1, q):
        if p > lower and prime(p):
            return p
    raise AssertionError('the sample has no such prime')


def bound_parts(m, a):
    k = 4*(256*(8*a+16))**16
    d = 6*a+4
    # Keep the exponent explicit. Building the full threshold is unnecessary.
    return 4*2**20*(m*m)**5, k*factorial(17)+1, 1000*4**d*factorial(d)


def main():
    for m,k,j,w in [(4,2,9,2),(4,3,12,2),(12,2,13,2),(20,2,16,3)]:
        q = m**k
        p = interval_prime(q,j,w)
        assert prime(p) and (p-1)%q == 0 and 2**j < p < 2**(j+w)
        print(f'{q=}, dyadic interval (2^{j}, 2^{j+w}): {p}')
    for m,a in [(4,1),(8,3),(18480*7,16)]:
        fixed, exp4, last = bound_parts(m,a)
        assert 2*exp4 > max(fixed,last,200).bit_length()
        print(f'M={m}, A={a}: the dominating X_* term is 4^e; e has {exp4.bit_length()} bits')
    print('These small searches exercise the search procedure below the sufficient threshold.')


if __name__=='__main__':
    main()
