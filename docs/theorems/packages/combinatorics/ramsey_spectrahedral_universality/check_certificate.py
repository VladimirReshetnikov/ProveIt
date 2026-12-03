#!/usr/bin/env python3
"""Check stored rational certificates without regenerating the frame construction."""
import json
import sys
from fractions import Fraction
from pathlib import Path
import numpy as np
import sympy as s


def verify(c):
    n,k,D,l,p=[c[key] for key in ('n','k','ambient_dimension','subspace_dimension','prime')]
    assert n*k==D and k==4*n and s.isprime(p)
    B=[s.Matrix(b) for b in c['basis']]
    G=s.Matrix(c['normalized_witness'])
    assert len(B)==l and all(b==b.T for b in B)
    assert s.Matrix.hstack(*(b.reshape(n*n,1) for b in B)).rank()==l
    assert G.is_positive_definite and s.trace(G)==1
    assert s.Matrix.hstack(*(b.reshape(n*n,1) for b in B),G.reshape(n*n,1)).rank()==l
    X=s.Matrix(c['pre_normalization_representatives']).T
    Y=s.Matrix(c['unit_sphere_representatives']).T
    assert X.rows==Y.rows==D and X.cols==Y.cols
    assert c['include_negatives'] and 2*Y.cols==c['point_count']
    assert all(sum(a*a for a in Y[:,i])==1 for i in range(Y.cols))
    _, cols=X.rref(); assert len(cols)==D
    # Reconstruct the congruence from paired points, without any quaternion code.
    Q=Y[:,list(cols)]*X[:,list(cols)].inv()
    assert Q*X==Y and Q.T*Q==s.kronecker_product(s.eye(k),G)
    # Upper rank bound from annihilation by every independent target matrix.
    base=X[:,0]; R0=s.Matrix(k,n,list(base)).T; R0=R0*R0.T
    assert R0==s.eye(n)
    for i in range(X.cols):
        R=s.Matrix(k,n,list(X[:,i])).T
        diff=R*R.T-R0
        assert all(s.trace(b*diff)==0 for b in B)
    # Lower rank bound: independent elimination on the FINAL normalized points.
    target=D*(D+1)//2-l
    assert Y.cols==target+1==c['verified_rank']+1
    def mod(x):
        q=Fraction(str(x)); return (q.numerator*pow(q.denominator,-1,p))%p
    V=np.array([[mod(v) for v in Y[:,i]] for i in range(Y.cols)],dtype=np.int64)
    i,j=np.triu_indices(D)
    # Work transposed, eliminate on column vectors; no dependence on saved pivots.
    R=(V[:,i]*V[:,j])%p
    A=((R[1:]-R[0])%p).T.copy()
    rank=0
    for cidx in range(A.shape[1]):
        indices=np.flatnonzero(A[rank:,cidx])
        assert indices.size
        q=rank+int(indices[0]); A[[q,rank]]=A[[rank,q]]
        coeff=pow(int(A[rank,cidx]),-1,p)
        A[rank,cidx:]=A[rank,cidx:]*coeff%p
        nz=np.flatnonzero(A[rank+1:,cidx])+rank+1
        if nz.size:
            A[nz,cidx:]=(A[nz,cidx:]-A[nz,cidx,None]*A[rank,cidx:])%p
        rank+=1
    assert rank==target
    return f'PASS: D={D}, exact outer-product difference rank={rank}, {2*Y.cols} rational unit points; exact congruence and full span verified'

if __name__=='__main__':
    f=Path(sys.argv[1]) if len(sys.argv)>1 else Path('certificates.json')
    for name,cert in json.loads(f.read_text()).items():
        print(name,verify(cert),flush=True)
