#!/usr/bin/env python3
"""Construct a finite integer matrix-shape workload using exact arithmetic.

The input B is a cap in bits: every output tensor has log asymptotic rank
at most B*log(2), under the imported spectral sum formula.  The rational
grid and binary multiplicities approximate the interior density rho.
No near-optimality guarantee is claimed for the default finite parameters.
"""
from __future__ import annotations
import argparse
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path


def floor_power_two(exponent: Fraction) -> int:
    """Return floor(2**exponent), certified by exact integer powers."""
    p,q=exponent.numerator,exponent.denominator
    assert p>=0 and q>=1
    quotient,remainder=divmod(p,q)
    if remainder==0:
        return 1<<quotient
    threshold=1<<p
    low,high=1<<quotient,1<<(quotient+1)
    while high-low>1:
        mid=(low+high)//2
        if pow(mid,q)<=threshold:
            low=mid
        else:
            high=mid
    assert pow(low,q)<=threshold<pow(low+1,q)
    return low


def construct(bits:int,mesh:int,cutoff_parts:int,weight_scale:int):
    if bits<1 or mesh<3 or cutoff_parts<4 or weight_scale<1:
        raise ValueError('Require bits>=1, mesh>=3, cutoff_parts>=4, weight_scale>=1.')
    floor_coord=(mesh+cutoff_parts-1)//cutoff_parts
    if 3*floor_coord>mesh:
        raise ValueError('The grid has no point above this interior cutoff.')
    rows=[]
    for i in range(floor_coord,mesh-2*floor_coord+1):
        for j in range(floor_coord,mesh-i-floor_coord+1):
            k=mesh-i-j
            w=[Fraction(i,mesh),Fraction(j,mesh),Fraction(k,mesh)]
            exponents=[bits*(w[1]+w[0]*w[2]),
                       bits*(w[2]+w[0]*w[1]),
                       bits*(w[0]+w[1]*w[2])]
            dimensions=[floor_power_two(e) for e in exponents]
            denominator=(mesh-i)*(mesh-j)*(mesh-k)
            # rho=sqrt(mesh**3*i*j*k)/denominator, so the next floor is exact.
            multiplicity=math.isqrt((weight_scale**2*mesh**3*i*j*k)//denominator**2)
            if multiplicity==0:
                continue
            rows.append({'shape_grid':[i,j,k],'shape_grid_denominator':mesh,
                         'dimensions':[str(z) for z in dimensions],
                         'multiplicity':multiplicity,
                         'ideal_log_dimensions_in_bits':[{'numerator':e.numerator,
                                                          'denominator':e.denominator}
                                                         for e in exponents]})
    if not rows:
        raise ValueError('All rounded multiplicities were zero; increase weight_scale.')
    return {'construction':'Exact integer realization of a rational interior matrix-shape grid.',
            'status':'Finite illustrative workload. No finite-parameter optimality assertion.',
            'rank_cap_bits':bits,'rank_cap_natural_expression':f'{bits}*log(2)',
            'mesh':mesh,'interior_cutoff':f'1/{cutoff_parts}',
            'density_weight_scale':weight_scale,
            'distinct_grid_shapes':len(rows),'expanded_batch_size':sum(r['multiplicity'] for r in rows),
            'dimensions_encoding':'Decimal integer strings; multiplicities are not expanded.',
            'cap_certificate':'For each shape w, every dimension is floor(2**(B*u(w))), where the pair sums of u are 1-w_j**2. Coordinatewise monotonicity of the imported formula gives log asymptotic rank <= B*log(2). Every floor is verified by integer powers.',
            'rows':rows}


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--bits',type=int,default=64)
    p.add_argument('--mesh',type=int,default=20)
    p.add_argument('--cutoff-parts',type=int,default=10)
    p.add_argument('--weight-scale',type=int,default=10000)
    p.add_argument('--output',type=Path,default=Path(__file__).resolve().parents[1]/'verification'/'tensor'/'integer_batch_example.json')
    a=p.parse_args()
    batch=construct(a.bits,a.mesh,a.cutoff_parts,a.weight_scale)
    a.output.parent.mkdir(parents=True,exist_ok=True)
    a.output.write_text(json.dumps(batch,indent=2,sort_keys=True)+'\n')
    print(f'Wrote {batch["distinct_grid_shapes"]} shapes and '
          f'{batch["expanded_batch_size"]} encoded summands; every integer floor verified.')
    print('SHA-256:',hashlib.sha256(a.output.read_bytes()).hexdigest())


if __name__=='__main__':
    main()
