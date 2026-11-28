#!/usr/bin/env python3
"""Exact finite-ring stress checks for residue-kernel projector gluing.

This is an independent computational check, not a replacement for the proof.
Only Python's standard library is used. Idempotents are lifted through a basis
matrix modulo p^3 so that divisions by p in the row-factor formulas are valid
modulo p^2.
"""
from itertools import product
import json


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def add(a, b, mod, scale=1):
    return [[(x + scale*y) % mod for x, y in zip(ar, br)] for ar, br in zip(a, b)]


def scalar(a, c, mod):
    return [[c*x % mod for x in row] for row in a]


def mul(a, b, mod):
    if not a:
        return []
    width = len(b[0]) if b else 0
    return [[sum(a[i][k]*b[k][j] for k in range(len(b))) % mod
             for j in range(width)] for i in range(len(a))]


def rref(a, p, n=None):
    a = [row[:] for row in a]
    n = len(a[0]) if a else n
    pivots = []
    row = 0
    for col in range(n):
        k = next((k for k in range(row, len(a)) if a[k][col] % p), None)
        if k is None:
            continue
        a[row], a[k] = a[k], a[row]
        a[row] = [(v*pow(a[row][col], -1, p)) % p for v in a[row]]
        for i in range(len(a)):
            if i != row:
                c = a[i][col]
                a[i] = [(x-c*y) % p for x,y in zip(a[i], a[row])]
        pivots.append(col)
        row += 1
        if row == len(a):
            break
    return a, pivots


def rank_cols(cols, n, p):
    return len(rref([[v[i] for v in cols] for i in range(n)], p, len(cols))[1]) if cols else 0


def basis_kernel(s, n, p):
    rr, pivots = rref(s, p, n)
    ker = []
    for j in range(n):
        if j in pivots:
            continue
        v = [int(i == j) for i in range(n)]
        for i, c in enumerate(pivots):
            v[c] = -rr[i][j] % p
        ker.append(v)
    comp = []
    for e in eye(n):
        if rank_cols(ker+comp+[e], n, p) > len(ker)+len(comp):
            comp.append(e)
    cols = comp+ker
    return [[cols[j][i] for j in range(n)] for i in range(n)], len(comp)


def inverse(a, mod, p):
    n = len(a)
    z = [ar[:]+ir for ar,ir in zip(a,eye(n))]
    for j in range(n):
        k = next(k for k in range(j,n) if z[k][j] % p)
        z[k],z[j] = z[j],z[k]
        c = pow(z[j][j], -1, mod)
        z[j] = [x*c % mod for x in z[j]]
        for i in range(n):
            if i != j:
                c = z[i][j]
                z[i] = [(x-c*y) % mod for x,y in zip(z[i],z[j])]
    return [row[n:] for row in z]


def projection(s, n, p):
    k, q = basis_kernel(s, n, p)
    mod = p**3
    e = [[int(i == j and i < q) for j in range(n)] for i in range(n)]
    proj = mul(mul(k,e,mod),inverse(k,mod,p),mod)
    return proj,k,q


def zero(a):
    return all(x == 0 for row in a for x in row)


def rows(flat, n):
    return [list(flat[i:i+n]) for i in range(0,len(flat),n)]


def factor_through(s, proj, p, a, n):
    # Since ker(s) = ker(proj), each row of proj lies in the row span of s.
    choices = list(product(range(p),repeat=a))
    out=[]
    for target in proj:
        target=[x % p for x in target]
        out.append(list(next(c for c in choices if
            [sum(c[k]*s[k][j] for k in range(a)) % p for j in range(n)] == target)))
    return out


def run_kernel_case(p,n,a):
    mod=p*p
    mod3=p**3
    ident=eye(n)
    matrices=kernel_checks=factor_checks=column_checks=0
    ranks=set()
    cache={}
    for flat in product(range(mod),repeat=a*n):
        s=rows(flat,n)
        residue=tuple(x % p for x in flat)
        if residue not in cache:
            proj,k,q=projection(rows(residue,n),n,p)
            cache[residue]=(proj,k,q,factor_through(rows(residue,n),proj,p,a,n))
        proj,k,q,r=cache[residue]
        ranks.add(q)
        comp=add(ident,proj,mod3,-1)
        d=add(proj,scalar(comp,p,mod3),mod3)
        b=add(scalar(proj,p,mod3),comp,mod3)
        assert mul(d,b,mod3)==mul(b,d,mod3)==scalar(ident,p,mod3)
        # The exact divisions below use representatives modulo p^3.
        sq=mul(s,comp,mod3)
        assert all(x % p == 0 for row in sq for x in row)
        t=[[x//p for x in row] for row in sq]
        prs=add(proj,mul(r,s,mod3),mod3,-1) if a else proj
        assert all(x % p == 0 for row in prs for x in row)
        u=[[x//p for x in row] for row in prs]
        h=add(mul(s,proj,mod3),t,mod3)+b
        left=[r[i]+add(u,comp,mod3)[i] for i in range(n)]
        stack=s+scalar(ident,p,mod3)
        assert mul(h,d,mod)==[[x % mod for x in row] for row in stack]
        assert mul(left,stack,mod)==[[x % mod for x in row] for row in d]
        factor_checks+=2
        dk=mul(d,k,mod)
        for j in range(a,n):
            assert all(p*dk[i][j] % mod == 0 for i in range(n))
            column_checks+=1
        for z in product(range(mod),repeat=n):
            zz=[[v] for v in z]
            lhs=zero(mul(d,zz,mod))
            rhs=zero(mul(s,zz,mod)) and all(p*v % mod==0 for v in z)
            assert lhs==rhs,(p,n,a,s,z,d)
            kernel_checks+=1
        matrices+=1
    return dict(p=p,n=n,a=a,matrices=matrices,ranks=sorted(ranks),
                kernel_checks=kernel_checks,row_factor_checks=factor_checks,
                divided_column_checks=column_checks)


def run_gauge_case(p):
    # N=2, a=1, r=1, m0=0; e is the first coordinate.
    mod=p*p
    n=2
    count=0
    for flat in product(range(mod),repeat=n):
        s=[list(flat)]
        proj,_,_=projection(s,n,p)
        d=add(proj,scalar(add(eye(n),proj,mod,-1),p,mod),mod)
        for x in product(range(mod),repeat=n+1):
            u=list(x[:n]); v=x[n]
            diff=[[u[0]-v],[u[1]]]
            glued=zero(mul(d,diff,mod)) and p*(v-1)%mod==0
            good=[]
            for j in range(p):
                y=(1+p*j)%mod
                norm=[(u[0]*y-1)%mod,(u[1]*y)%mod]
                if v*y%mod==1 and all(p*t%mod==0 for t in norm) and zero(mul(s,[[t] for t in norm],mod)):
                    good.append(y)
            assert len(good)==int(glued),(p,s,x,good,glued)
            if glued:
                assert good[0]==(2-v)%mod # inverse of I+A is I-A
            count+=1
    return dict(p=p,affine_gauge_checks=count)


def matrix_gauge_case(p):
    mod=p*p
    count=0
    # All square-zero gauges for r=2, together with all k having entries in pR.
    # This tests the noncommutative matrix version including characteristic two.
    for aa in product(range(p),repeat=4):
        a=scalar(rows(aa,2),p,mod)
        v=add(eye(2),a,mod)
        y=add(eye(2),a,mod,-1)
        assert zero(mul(a,a,mod))
        assert mul(v,y,mod)==mul(y,v,mod)==eye(2)
        for kk in product(range(p),repeat=4):
            k=scalar(rows(kk,2),p,mod)
            assert zero(mul(k,a,mod))
            assert mul(add(v,k,mod),y,mod)==add(eye(2),k,mod)
            count+=1
    return dict(p=p,matrix_gauge_checks=count)


def mixed_rank_case():
    # R = Z/4Z x Z/9Z. The two residue ranks are respectively 0 and 1.
    cases=[]
    for p,s in [(2,[[2,0]]),(3,[[1,0]])]:
        proj,_,q=projection(s,2,p)
        mod=p*p
        d=add(proj,scalar(add(eye(2),proj,mod,-1),p,mod),mod)
        truth=[]
        for z in product(range(mod),repeat=2):
            lhs=zero(mul(d,[[x] for x in z],mod))
            rhs=zero(mul(s,[[x] for x in z],mod)) and all(p*x%mod==0 for x in z)
            truth.append((lhs,rhs))
        cases.append((q,truth))
    count=0
    for l,r in product(cases[0][1],cases[1][1]):
        assert (l[0] and r[0])==(l[1] and r[1])
        count+=1
    return dict(ring='Z/4Z x Z/9Z',residue_ranks=[c[0] for c in cases],
                product_kernel_checks=count)


def extension_residue_case():
    # F4 = F2[t]/(t^2+t+1), R=F4[e]/e^2. An element is lo + e*hi,
    # encoded as lo + 4*hi. Addition is XOR.
    def fm(x,y):
        v=0
        for j in range(2):
            if (y>>j)&1:
                v ^= x<<j
        if v&4:
            v ^= 7
        return v
    def rm(x,y):
        lo=fm(x&3,y&3)
        hi=fm(x&3,y>>2)^fm(x>>2,y&3)
        return lo+4*hi
    def mv(a,z):
        out=[]
        for row in a:
            v=0
            for x,y in zip(row,z): v ^= rm(x,y)
            out.append(v)
        return out
    count=0
    for s in product(range(16),repeat=2):
        s0=[x&3 for x in s]
        if s0==[0,0]:
            proj=[[0,0],[0,0]]
        else:
            j=next(i for i,x in enumerate(s0) if x)
            c=[0,0]
            c[j]=next(x for x in range(1,4) if fm(s0[j],x)==1)
            proj=[[fm(c[i],s0[k]) for k in range(2)] for i in range(2)]
        d=[[proj[i][j]^rm(4,int(i==j)^proj[i][j]) for j in range(2)] for i in range(2)]
        for z in product(range(16),repeat=2):
            lhs=mv(d,z)==[0,0]
            rhs=mv([s],z)==[0] and all(rm(4,x)==0 for x in z)
            assert lhs==rhs,(s,z,proj,d)
            count+=1
    return dict(ring='F4[e]/(e^2)',uniformizer='e',extension_kernel_checks=count)


if __name__=='__main__':
    result={
      'kernel_cases':[run_kernel_case(*c) for c in
                      [(2,2,0),(2,2,1),(3,2,1),(2,2,2),(2,3,2)]],
      'affine_gauge_cases':[run_gauge_case(p) for p in (2,3)],
      'matrix_gauge_cases':[matrix_gauge_case(p) for p in (2,3)],
      'mixed_rank_case':mixed_rank_case(),
      'extension_residue_case':extension_residue_case(),
      'arbitrary_entry_lift_counterexample':{'ring':'Z/4Z','P':3,'D':3,'B':0,
                                           'BD':0,'expected_pi':2},
      'status':'all exact checks passed'
    }
    print(json.dumps(result,indent=2))
