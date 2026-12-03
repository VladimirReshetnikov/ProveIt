"""Reproduce exact checks. Run: python3 verify.py"""
from __future__ import annotations
import random
from fractions import Fraction as F
from branchwood import BranchWood, invdet, matmul


def check_exponents():
    def w(x,y,z):
        x,y,z=sorted((F(x),F(y),F(z)),reverse=True)
        return x+y+max(F(0),(x+y)*z-x*y)**2/(4*x*y*z)
    mu, nu = F(25,31),F(161,320)
    macro=w(1,1,mu)-mu
    micro=w(1,mu,nu)-nu
    local=mu+nu
    assert macro==F(131,100)
    assert micro==F(52297289,39928000)<macro
    assert local==F(12991,9920)<macro
    assert 2*nu<macro and 2-mu==F(37,31)
    mu0,nu0=F(13,16),F(17,32)
    # Weaker input: square exponent <= 9/4 and dual exponent >= 1/2.
    assert F(7,4)-mu0/2 == 1+3*mu0/4-nu0/2 == mu0+nu0 == F(43,32)
    print('exponents:', 'macro',macro,'micro',micro,'local',local,'space',2-mu)


def random_matrix(n,p,rng):
    while True:
        a=[[rng.randrange(p) for _ in range(n)] for _ in range(n)]
        try:
            invdet(a,p)
        except ValueError:
            continue
        return a


def exercise(n,p,b,B,seed,steps,mode):
    rng=random.Random(seed)
    root=random_matrix(n,p,rng)
    ds=BranchWood(root,p,b,B)
    matrices=[root]
    oracle=[invdet(root,p)]
    checks=rejected=0
    for t in range(steps):
        if mode=='chain':
            par=len(matrices)-1
        elif mode=='replay':
            # Repeatedly fork exactly before a checkpoint would have rebuilt.
            par=min(len(matrices)-1,2*B-1) if t>=2*B else len(matrices)-1
        elif mode=='comb':
            par=len(matrices)-1 if t%3 else rng.randrange(len(matrices))
        else:
            par=rng.randrange(len(matrices)) if rng.random()<.35 else len(matrices)-1
        i,j,d=rng.randrange(n),rng.randrange(n),rng.randrange(p)
        a=[row[:] for row in matrices[par]]
        a[i][j]=(a[i][j]+d)%p
        before=(len(ds.versions),ds.micro_marks,ds.macro_marks,ds.extensions)
        try:
            exact=invdet(a,p)
        except ValueError:
            try:
                ds.update(par,i,j,d)
                raise AssertionError('singular update accepted')
            except ValueError:
                pass
            assert before==(len(ds.versions),ds.micro_marks,ds.macro_marks,ds.extensions)
            rejected+=1
        else:
            v=ds.update(par,i,j,d)
            assert v==len(matrices)
            matrices.append(a)
            oracle.append(exact)
            assert ds.determinant(v)==exact[1]
            # Independent product check on the oracle's own inverse.
            if t%23==0:
                assert matmul(a,exact[0],p)==[[int(i==j) for j in range(n)] for i in range(n)]
            for vi in (v,par,rng.randrange(len(matrices)),0):
                assert ds.determinant(vi)==oracle[vi][1]
                if t%13==0:
                    for r in range(n):
                        for c in range(n):
                            assert ds.query(vi,r,c)==oracle[vi][0][r][c]
                            checks+=1
                else:
                    for _ in range(3):
                        r,c=rng.randrange(n),rng.randrange(n)
                        assert ds.query(vi,r,c)==oracle[vi][0][r][c]
                        checks+=1
        ds.check_accounting(full=(t%39==0))
    ds.check_accounting(full=True)
    assert ds.macro_marks>0 or max(v.depth for v in ds.versions)<2*B
    print(f'{mode:6} n={n:2} p={p:3} b={b:2} B={B:2} accepted={len(matrices)-1:4} rejected={rejected:3} micro={ds.micro_marks:3} macro={ds.macro_marks:3} descriptors={ds.extensions:4} entry_checks={checks}')
    return len(matrices)-1,rejected,checks


def dag_test():
    # Strict upper-triangular adjacency; every branch remains nonsingular.
    p,n=101,9
    rng=random.Random(171)
    ds=BranchWood([[int(i==j) for j in range(n)] for i in range(n)],p,2,4)
    versions=[[[0]*n for _ in range(n)]]
    checks=0
    for t in range(210):
        par=rng.randrange(len(versions)) if t%4==0 else len(versions)-1
        i=rng.randrange(n-1);j=rng.randrange(i+1,n);d=rng.randrange(p)
        a=[r[:] for r in versions[par]];a[i][j]=(a[i][j]+d)%p
        v=ds.update(par,i,j,-d);assert v==len(versions);versions.append(a)
        for w in (v,rng.randrange(len(versions))):
            assert ds.determinant(w)==1
            s=rng.randrange(n)
            path=[0]*n;path[s]=1
            for x in range(s,n):
                for y in range(x+1,n):
                    path[y]=(path[y]+path[x]*versions[w][x][y])%p
            for y in range(n):
                assert ds.query(w,s,y)==path[y]
                checks+=1
    ds.check_accounting(full=True)
    print('DAG historical path-sum checks:',checks)
    return checks


if __name__=='__main__':
    check_exponents()
    configs=[(6,101,2,4,16,320,'chain'),(9,101,2,8,17,440,'replay'),
             (8,7,2,4,18,460,'comb'),(11,101,3,9,19,500,'mixed'),
             (5,2,1,1,20,300,'mixed'),(8,13,4,4,21,350,'mixed'),
             (12,101,1,12,22,280,'chain')]
    totals=[0,0,0]
    for cfg in configs:
        for i,x in enumerate(exercise(*cfg)):
            totals[i]+=x
    dag=dag_test()
    print(f'PASS: {totals[0]} accepted matrix updates, {totals[1]} rejected singular attempts, {totals[2]} inverse-entry checks, {dag} DAG checks.')
