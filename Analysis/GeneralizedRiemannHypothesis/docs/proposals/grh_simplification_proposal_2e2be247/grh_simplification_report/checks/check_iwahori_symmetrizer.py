#!/usr/bin/env python3
"""Exact finite checks of a denominator-free spherical symmetrizer identity.

This is a consistency check, not a proof for every rank or every Hecke module.
The induced module is constructed in the standard finite-Hecke basis T_w v.
All Bernstein variables act by recursive cross relations without dividing by
differences of roots, so repeated roots are tested directly.
"""
from functools import cache
from fractions import Fraction
from itertools import permutations, product
import json


def verify(n, q, roots, check_relations=True):
    q = Fraction(q)
    roots = tuple(map(Fraction, roots))
    perms = tuple(permutations(range(n)))
    identity = tuple(range(n))
    dim = len(perms)
    loc = {w: k for k, w in enumerate(perms)}
    zero = (Fraction(0),) * dim

    def add(a, b):
        return tuple(x+y for x,y in zip(a,b))

    def scale(c, a):
        return tuple(c*x for x in a)

    def basis(w):
        return tuple(Fraction(k == loc[w]) for k in range(dim))

    def swap(w, j):
        return tuple(j+1 if x == j else j if x == j+1 else x for x in w)

    @cache
    def length(w):
        return sum(a>b for i,a in enumerate(w) for b in w[i+1:])

    @cache
    def T_basis(j,w):
        sw = swap(w,j)
        if length(sw) > length(w):
            return basis(sw)
        return add(scale(q,basis(sw)),scale(q-1,basis(w)))

    def T(j,a):
        ans = list(zero)
        for k,(c,w) in enumerate(zip(a,perms)):
            if c:
                sw=swap(w,j)
                if length(sw)>length(w):
                    ans[loc[sw]]+=c
                else:
                    ans[loc[sw]]+=q*c
                    ans[k]+=(q-1)*c
        return tuple(ans)

    @cache
    def X_basis(i,w):
        if w == identity:
            return scale(roots[i],basis(identity))
        j = next(j for j in range(n-1) if length(swap(w,j)) < length(w))
        w0 = swap(w,j)
        si = j+1 if i == j else j if i == j+1 else i
        ans = T(j,X_basis(si,w0))
        if i in (j,j+1):
            ans = add(ans,scale((q-1)*(1 if i == j else -1),X_basis(j,w0)))
        return ans

    def X(i,a):
        ans=zero
        for c,w in zip(a,perms):
            if c:
                ans=add(ans,scale(c,X_basis(i,w)))
        return ans

    counts={'quadratic':0,'braid':0,'commuting_torus':0,'Bernstein':0}
    if check_relations:
        for w in perms:
            b=basis(w)
            for j in range(n-1):
                assert T(j,T(j,b))==add(scale(q-1,T(j,b)),scale(q,b))
                counts['quadratic']+=1
                for i in range(n):
                    si=j+1 if i==j else j if i==j+1 else i
                    rhs=T(j,X(si,b))
                    if i in (j,j+1):
                        rhs=add(rhs,scale((q-1)*(1 if i==j else -1),X(j,b)))
                    assert X(i,T(j,b))==rhs
                    counts['Bernstein']+=1
            for j in range(n-2):
                assert T(j,T(j+1,T(j,b)))==T(j+1,T(j,T(j+1,b)))
                counts['braid']+=1
            for i in range(n):
                for j in range(i):
                    assert X(i,X(j,b))==X(j,X(i,b))
                    counts['commuting_torus']+=1

    # C v = sum_w T_w v. Apply P_roots(X) = product_{i<j}(X_i-roots[j]).
    result=(Fraction(1),)*dim
    scalar=Fraction(1)
    for i in range(n):
        for j in range(i+1,n):
            result=add(X(i,result),scale(-roots[j],result))
            scalar*=q*roots[i]-roots[j]
    assert result==scale(scalar,basis(identity)), (n,q,roots,result,scalar)

    # Fixed *right* parabolic-coset product. No generic-root division occurs.
    @cache
    def reduced_word(w):
        if w==identity:
            return ()
        j=next(j for j in range(n-1) if length(swap(w,j))<length(w))
        return (j,)+reduced_word(swap(w,j))

    def Hecke(w,a):
        for j in reversed(reduced_word(w)):
            a=T(j,a)
        return a

    tail=tuple(w for w in perms if w[0]==0) if n else (identity,)

    def E(a):
        ans=zero
        for w in tail:
            ans=add(ans,Hecke(w,a))
        return ans

    u=[]
    for j in range(n):
        a=basis(identity)
        # T_1 ... T_j v: apply the rightmost generator first.
        for h in reversed(range(j)):
            a=T(h,a)
        u.append(E(a))
    partial=[]
    s=zero
    for a in u:
        s=add(s,a)
        partial.append(s)
    assert partial[-1]==(Fraction(1),)*dim
    recurrence_count=0
    for k in range(2,n+1):
        lhs=add(X(0,partial[k-1]),scale(-roots[k-1],partial[k-1]))
        rhs=add(scale(q,X(0,partial[k-2])),scale(-roots[k-1],partial[k-2]))
        assert lhs==rhs
        recurrence_count+=1
    local=partial[-1]
    local_scalar=Fraction(1)
    for j in range(1,n):
        local=add(X(0,local),scale(-roots[j],local))
        local_scalar*=q*roots[0]-roots[j]
    assert local==scale(local_scalar,u[0])

    # Clearing all Bernstein-ratio inverses yields only dominant U operators.
    def U(j,a):
        for h in range(j):
            a=X(h,a)
        normalization=j*n-j*(j+1)//2
        return scale(q**(-normalization),a)

    source_form=(Fraction(1),)*dim
    source_scalar=scalar
    beta=Fraction(1)
    for i in range(n-1):
        if i:
            beta*=roots[i-1]*q**(-(n-i))
        source_scalar*=beta**(n-1-i)
        for j in range(i+1,n):
            source_form=add(scale(q**(n-1-i),U(i+1,source_form)),
                            scale(-roots[j],U(i,source_form)))
    assert source_form==scale(source_scalar,basis(identity))

    # A negative control detects the reversed coset-product order.
    wrong_order_differs=None
    if n>=3:
        wrong=zero
        for j in range(n):
            a=basis(identity)
            for h in range(j):
                a=T(h,a)
            wrong=add(wrong,E(a))
        wrong_order_differs=wrong!=partial[-1]
        assert wrong_order_differs
    return {'rank':n,'q':str(q),'roots':list(map(str,roots)),
            'dimension':dim,'scalar':str(scalar),'relations_checked':counts,
            'identity':True,'parabolic_product':True,
            'parabolic_recurrences':recurrence_count,
            'parabolic_certificate':True,'source_U_certificate':True,
            'wrong_coset_order_detected':wrong_order_differs}


def check_source_coset_coordinates(n,q,i):
    """The two-digit coordinate bijection for (I s_i t_i I)^2.

    Tested over Z/p^2 for p=q in {2,3}; the proof for general valuation
    rings is the same triangular residue-section argument. This checks the
    carry term a*bprime, which must not be omitted in the matrix product.
    """
    r=i-1
    s=n-i-1
    width=r+s+r*s
    seen=set()
    nonzero_carries=0
    for params in product(range(q),repeat=2*width):
        left=params[:width]
        right=params[width:]
        a=left[:r]
        b=left[r:r+s]
        c=left[r+s:]
        ap=right[:r]
        bp=right[r:r+s]
        d=right[r+s:]
        carry=tuple(a[x]*bp[y] for x in range(r) for y in range(s))
        cross=tuple((c[k]+q*d[k]+carry[k])%(q*q) for k in range(r*s))
        output=a+ap+bp+b+cross
        assert output not in seen
        seen.add(output)
        nonzero_carries+=any(carry)
        # Inversion is residue-by-residue after the other blocks are known.
        residual=tuple((cross[k]-carry[k])%(q*q) for k in range(r*s))
        assert tuple(z%q for z in residual)==c
        assert tuple(z//q for z in residual)==d
    assert len(seen)==q**(2*width)
    assert width==i*(n-i)-1
    return {'rank':n,'q':q,'prefix':i,'source_pairs':len(seen),
            'target_cosets':q**((i-1)*(n-i+1)+(i+1)*(n-i-1)),
            'nonzero_carry_cases':nonzero_carries,'bijection':True}


if __name__=='__main__':
    reports=[]
    for n in range(1,6):
        for q in [2,3]:
            cases=[tuple(range(n,0,-1)),(Fraction(3,2),)*n,
                   tuple(Fraction((i%2)+1) for i in range(n)),
                   tuple(Fraction(q)**i for i in range(n))]
            for roots in cases:
                reports.append(verify(n,q,roots,check_relations=n<=4))
    cosets=[]
    for q,top in [(2,5),(3,4)]:
        for n in range(2,top+1):
            for i in range(1,n):
                cosets.append(check_source_coset_coordinates(n,q,i))
    print(json.dumps({'case_count':len(reports),'cases':reports,
                      'source_coset_checks':cosets},indent=2))
