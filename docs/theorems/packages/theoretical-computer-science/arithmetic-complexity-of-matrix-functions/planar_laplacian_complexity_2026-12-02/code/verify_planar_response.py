#!/usr/bin/env python3
"""Exact finite checks for the doubled-ring planar determinant reduction.

These are checks of finite identities, not substitutes for the asymptotic proof.
Only SymPy and the Python standard library are required.
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
from time import perf_counter

import sympy as sp


def disk_network(r: int):
    b = 4*r+1
    # Boundary indices 0,...,b-1; interior level i=1 is innermost.
    idx = {(i,j): b+(i-1)*b+j for i in range(1,r+1) for j in range(b)}
    edges = [(idx[i,j], idx[i,(j+1)%b]) for i in range(1,r+1) for j in range(b)]
    edges += [(idx[i,j],idx[i+1,j]) for i in range(1,r) for j in range(b)]
    edges += [(idx[r,j],j) for j in range(b)]
    return b, b*(r+1), edges


def laplacian(n, edges, weights):
    out=sp.zeros(n)
    for (u,v),w in zip(edges, weights):
        out[u,u]+=w; out[v,v]+=w; out[u,v]-=w; out[v,u]-=w
    return out


def base_data(r):
    b,n,edges=disk_network(r)
    L=laplacian(n,edges,[sp.Integer(1)]*len(edges))
    A,E,D=L[:b,:b], L[:b,b:], L[b:,b:]
    Dinv=D.inv()
    harmonic=sp.eye(b).col_join(-Dinv*E.T)
    coordinates=[(i,j) for i in range(b) for j in range(i+1,b)]
    cols=[]
    for u,v in edges:
        ve=harmonic[u,:]-harmonic[v,:]
        cols.append(sp.Matrix([ve[i]*ve[j] for i,j in coordinates]))
    J=sp.Matrix.hstack(*cols)
    return b,n,edges,A,E,D,Dinv,harmonic,coordinates,J


def doubled_edges(b,n,edges):
    h=n-b
    plus=list(edges)
    other=lambda v: v if v<b else v+h
    minus=[(other(u),other(v)) for u,v in edges]
    return b+2*h, plus, minus


def rational_hash(M):
    return hashlib.sha256(str(M).encode()).hexdigest()


def modular_rank(M,p=1000003):
    """Exact finite-field certificate for full rational rank."""
    a=[]
    for i in range(M.rows):
        row=[]
        for j in range(M.cols):
            num,den=sp.fraction(M[i,j])
            assert int(den)%p!=0
            row.append(int(num)%p*pow(int(den)%p,p-2,p)%p)
        a.append(row)
    rank=0
    for col in range(M.cols):
        pivot=next((i for i in range(rank,M.rows) if a[i][col]),None)
        if pivot is None:continue
        a[rank],a[pivot]=a[pivot],a[rank]
        inv=pow(a[rank][col],p-2,p)
        a[rank]=[(x*inv)%p for x in a[rank]]
        for i in range(rank+1,M.rows):
            if a[i][col]:
                c=a[i][col]
                a[i]=[(x-c*y)%p for x,y in zip(a[i],a[rank])]
        rank+=1
    return rank


def check_rank(r):
    started=perf_counter()
    b,n,edges,A,E,D,Dinv,harmonic,coordinates,J=base_data(r)
    rank=modular_rank(J)
    assert rank==len(edges)==b*(b-1)//2
    N,ep,em=doubled_edges(b,n,edges)
    degree=[0]*N
    for u,v in ep+em: degree[u]+=1; degree[v]+=1
    assert len(set(tuple(sorted(e)) for e in ep+em))==len(ep+em)
    assert N==(2*r+1)*b and len(ep+em)==4*r*b and max(degree)<=4
    Lambda=A-E*Dinv*E.T
    assert Lambda*sp.ones(b,1)==sp.zeros(b,1)
    # Verify dLambda(e)=v_e v_e^T by independent symbolic Schur differentiation.
    for k,(u,v) in enumerate(edges):
        Lp=laplacian(n,[(u,v)],[sp.Integer(1)])
        Ap,Ep,Dp=Lp[:b,:b],Lp[:b,b:],Lp[b:,b:]
        exact=Ap-Ep*Dinv*E.T-E*Dinv*Ep.T+E*Dinv*Dp*Dinv*E.T
        ve=harmonic[u,:]-harmonic[v,:]
        assert exact==ve.T*ve
    return {
        'r':r,'boundary':b,'disk_interior':n-b,'disk_edges':len(edges),
        'doubled_vertices':N,'doubled_edges':len(ep+em),'max_degree':max(degree),
        'jacobian_shape':list(J.shape),'jacobian_exact_rank':rank,
        'full_rank_certificate_prime':1000003,
        'jacobian_sha256':rational_hash(J),
        'independent_schur_derivative_checks':len(edges),
        'seconds':round(perf_counter()-started,3),
    }


def check_signed_limit():
    b,n,edges,A,E,D,Dinv,harmonic,coordinates,J=base_data(1)
    d=b-1; h=n-b
    U=sp.eye(d).col_join(-sp.ones(1,d))
    K=E*Dinv*Dinv*E.T
    B0=sp.eye(b)+2*K
    G=U.T*B0.inv()*U
    H=G.inv()
    assert B0==B0.T and G==G.T
    # Rational translation makes the limiting dense matrix exactly Z.
    Z=sp.eye(d)
    Z[0,1]=Z[1,0]=sp.Rational(1,7)
    Z[1,2]=Z[2,1]=-sp.Rational(1,9)
    Z[2,3]=Z[3,2]=sp.Rational(1,11)
    Y=Z-H
    lift=lambda Y: J.inv()*sp.Matrix([(U*Y*U.T)[i,j] for i,j in coordinates])
    ell=lift(Y)
    target=B0+U*Y*U.T
    assert target.det()==B0.det()*G.det()*Z.det()
    symcoords=[(i,j) for i in range(d) for j in range(i,d)]
    directions=[]; wanted=[]
    Zinv=Z.inv()
    for i,j in symcoords:
        V=sp.zeros(d);V[i,j]=1;V[j,i]=1
        if i==j: V[i,i]=1
        directions.append(lift(V))
        wanted.append(Zinv[i,j]*(1 if i==j else 2))
    N,ep,em=doubled_edges(b,n,edges)
    records=[]
    for den in [100,1000,10000]:
        t=sp.Rational(1,den)
        cp=[1/t+v for v in ell]
        cm=[-1/t]*len(edges)
        Q=sp.eye(N)+laplacian(N,ep,cp)+laplacian(N,em,cm)
        Qinv=Q.inv()
        S=Q[:b,:b]-Q[:b,b:]*Q[b:,b:].inv()*Q[b:,:b]
        assert Q.det()==Q[b:,b:].det()*S.det()
        # Independent check of the two-copy massive response formula.
        Lplus=laplacian(n,edges,[1+t*v for v in ell])
        Ap,Ep,Dp=Lplus[:b,:b],Lplus[:b,b:],Lplus[b:,b:]
        direct=sp.eye(b)+(Ap-Ep*(Dp+t*sp.eye(h)).inv()*Ep.T)/t
        direct-=(A-E*(D-t*sp.eye(h)).inv()*E.T)/t
        assert S==direct
        derivatives=[]
        for v in directions:
            value=sp.Integer(0)
            for k,(a,c) in enumerate(ep):
                value+=v[k]*(Qinv[a,a]+Qinv[c,c]-2*Qinv[a,c])
            derivatives.append(value)
        schurerr=max(abs(x) for x in S-target)
        graderr=max(abs(a-c) for a,c in zip(derivatives,wanted))
        records.append({
            't':str(t),'schur_max_error':float(schurerr),
            'schur_error_over_t':float(schurerr/t),
            'normalized_gradient_max_error':float(graderr),
            'gradient_error_over_t':float(graderr/t),
            'determinant_schur_identity_exact':True,
            'massive_response_identity_exact':True,
            'normalized_gradient_coordinates':len(derivatives),
        })
    assert records[-1]['schur_max_error']<records[0]['schur_max_error']/50
    assert records[-1]['normalized_gradient_max_error']<records[0]['normalized_gradient_max_error']/50
    return {
        'r':1,'U':str(U),'B0':str(B0),'G_inverse':str(H),
        'dense_translation_rational':True,'determinant_lemma_exact':True,
        'checks':records,
        'interpretation':'Finite exact identities plus a convergence illustration; the proof supplies the asymptotic limit.',
    }


def main():
    ranks=[]
    for r in [1,2]:
        result=check_rank(r)
        ranks.append(result)
        print('Finished exact rank check',r,flush=True)
    signed=check_signed_limit()
    results={'rank_checks':ranks,'signed_limit':signed}
    here=Path(__file__).resolve().parent.parent/'verification'
    (here/'planar_response_verification.json').write_text(json.dumps(results,indent=2)+'\n')
    print(json.dumps(results,indent=2))


if __name__=='__main__':main()
