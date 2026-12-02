#!/usr/bin/env python3
"""Sample the paper's positive rational grid. No guarantee at unproved budgets.
Coordinates are encoded as integer numerator / the common denominator P.
"""
import argparse
import json
import secrets
import sys


def sample(m: int, s: int, b: int, both: bool = False):
    if m < 2 or s < 1 or b < 0:
        raise ValueError('Require m >= 2, s >= 1, and b >= 0.')
    N = m*m
    D = 1 << s
    L = max(m,D)
    T = (N + 2*s*s + 2)**(s+2)
    Delta = D**s
    required = (8 if both else 4)*(s+1)*T*Delta*L
    qbits = (required-1).bit_length()
    Q = 1 << qbits
    P = Q << b
    matrices = [[[str(P+secrets.randbits(qbits)) for _ in range(m)]
                 for _ in range(m)] for _ in range(s+1)]
    return {'m': m, 's': s, 'box_bits': b, 'both': both,
            'common_denominator': str(P), 'grid_size': str(Q),
            'matrix_numerators': matrices,
            'note': ('Each entry is its numerator divided by common_denominator. '
                     'The 3/4 guarantee is conditional on border nonmembership at this budget; '
                     'the sample is not verified.')}

if __name__ == '__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('m',type=int)
    p.add_argument('s',type=int)
    p.add_argument('--box-bits',type=int,default=0)
    p.add_argument('--both',action='store_true')
    p.add_argument('--output',default='-')
    a=p.parse_args()
    # Python 3.11's integer string-conversion limit is intended for untrusted input;
    # the decimal lengths here are explicitly determined by the chosen parameters.
    if hasattr(sys,'set_int_max_str_digits'):
        sys.set_int_max_str_digits(0)
    data=sample(a.m,a.s,a.box_bits,a.both)
    if a.output=='-':
        json.dump(data,sys.stdout,indent=2); print()
    else:
        with open(a.output,'w',encoding='utf8') as f: json.dump(data,f,indent=2)
