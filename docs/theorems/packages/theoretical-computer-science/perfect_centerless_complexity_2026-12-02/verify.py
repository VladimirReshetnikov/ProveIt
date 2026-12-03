#!/usr/bin/env python3
"""Finite checks of the new equivariant construction and block identities.
Standard library only. No implementation of the imported fast algorithms.
"""
import itertools
import random

rng = random.Random(20261202)


def zero(n, m):
    return [[0]*m for _ in range(n)]


def eye(n):
    return [[int(i==j) for j in range(n)] for i in range(n)]


def tr(a):
    return [list(r) for r in zip(*a)]


def flat(a):
    return [x for r in a for x in r]


def add(a,b,p):
    return [[(x+y)%p for x,y in zip(r,s)] for r,s in zip(a,b)]


def scale(a,c,p):
    return [[c*x%p for x in r] for r in a]


def mul(a,b,p):
    return [[sum(x*y for x,y in zip(r,c))%p for c in zip(*b)] for r in a]


def rank(a,p):
    a = [[x%p for x in r] for r in a]
    if not a: return 0
    i=0
    for j in range(len(a[0])):
        h=next((h for h in range(i,len(a)) if a[h][j]),None)
        if h is None: continue
        a[i],a[h]=a[h],a[i]
        a[i]=[x*pow(a[i][j],-1,p)%p for x in a[i]]
        for h in range(len(a)):
            if h!=i and a[h][j]:
                a[h]=[(x-a[h][j]*y)%p for x,y in zip(a[h],a[i])]
        i+=1
        if i==len(a): break
    return i


def inv(a,p):
    n=len(a); x=[list(r)+s for r,s in zip(a,eye(n))]
    for i in range(n):
        h=next(h for h in range(i,n) if x[h][i]%p)
        x[h],x[i]=x[i],x[h]
        x[i]=[v*pow(x[i][i]%p,-1,p)%p for v in x[i]]
        for j in range(n):
            if j!=i: x[j]=[(v-x[j][i]*w)%p for v,w in zip(x[j],x[i])]
    return [r[n:] for r in x]


def trace(a,p):
    return sum(a[i][i] for i in range(len(a)))%p


def dot(u,v,q,p):
    return mul([u],mul(q,[[x] for x in v],p),p)[0][0]


def mv(a,v,p):
    return [r[0] for r in mul(a,[[x] for x in v],p)]


def compose(h,k):
    return tuple(h[k[i]] for i in range(5))


def pinv(h):
    return tuple(h.index(i) for i in range(5))


H=[h for h in itertools.permutations(range(5)) if sum(h[i]>h[j] for i in range(5) for j in range(i+1,5))%2==0]
ID=tuple(range(5))
assert len(H)==60


def action(h,p):
    # W basis e_i-e_4, i=0,...,3. Its coordinates are the first four entries.
    return [[(int(h[j]==i)-int(h[4]==i))%p for j in range(4)] for i in range(4)]


def orthogonal_basis(q,p):
    basis=[]
    for v in itertools.product(range(p),repeat=4):
        u=list(v)
        for w in basis:
            c=dot(u,w,q,p)*pow(dot(w,w,q,p),-1,p)%p
            u=[(a-c*b)%p for a,b in zip(u,w)]
        if dot(u,u,q,p): basis.append(u)
        if len(basis)==4: return tr(basis)
    raise AssertionError('basis not found')


def run_prime(p):
    Q=[[1+int(i==j) for j in range(4)] for i in range(4)]
    Qinv=inv(Q,p)
    inv2=pow(2,-1,p); inv4=pow(4,-1,p)
    A={h:action(h,p) for h in H}
    Ai={h:A[pinv(h)] for h in H}
    assert len({tuple(flat(a)) for a in A.values()})==60
    for h in H:
        assert mul(mul(tr(A[h]),Q,p),A[h],p)==Q
    assert rank([r for h in H for r in add(A[h],scale(eye(4),-1,p),p)],p)==4
    # D(u,v) = symmetrized rank-one operator minus its scalar trace.
    def D(u,v):
        a=mul([[x] for x in u],mul([v],Q,p),p)
        b=mul([[x] for x in v],mul([u],Q,p),p)
        return add(scale(add(a,b,p),inv2,p),scale(eye(4),-inv4*dot(u,v,Q,p),p),p)
    U=eye(4)
    ds=[D(u,v) for u in U for v in U]
    assert all(trace(a,p)==0 and mul(mul(Qinv,tr(a),p),Q,p)==a for a in ds)
    z_basis=[]
    for z in ds:
        if rank([flat(a) for a in z_basis+[z]],p)>len(z_basis): z_basis.append(z)
    assert len(z_basis)==9
    # Invariants: map coordinates of Z to concatenated (h z h^-1 - z) matrices.
    def conjugate(h,z): return mul(mul(A[h],z,p),Ai[h],p)
    invariant_rows=[]
    for z in z_basis:
        invariant_rows.append([v for h in H for v in flat(add(conjugate(h,z),scale(z,-1,p),p))])
    assert rank(invariant_rows,p)==9
    # Average on W is zero, which certifies vanishing coinvariants as well.
    avg=zero(4,4)
    for a in A.values(): avg=add(avg,a,p)
    assert avg==zero(4,4)
    O=orthogonal_basis(Q,p)
    T=mul(mul(O,[[1 if i==j and i<2 else p-1 if i==j else 0 for j in range(4)] for i in range(4)],p),inv(O,p),p)
    assert trace(T,p)==0 and rank(T,p)==4 and mul(mul(Qinv,tr(T),p),Q,p)==T
    def lam(z): return trace(mul(T,z,p),p)
    assert all(lam(D(u,v))==dot(mv(T,u,p),v,Q,p) for u in U for v in U)
    assert rank([[lam(D(u,v)) for v in U] for u in U],p)==4
    checked=0
    for t,d in [(1,1),(2,1),(2,2),(3,1),(3,2),(3,3)]:
        n=2*t # number of W blocks; first d are a, second d are b
        def B(v,w):
            z=zero(4,4)
            for i in range(d):
                z=add(z,D(v[i],w[d+i]),p)
                z=add(z,scale(D(w[i],v[d+i]),-1,p),p)
            return z
        basis=[[[int(i==j and k==l) for k in range(4)] for i in range(n)] for j in range(n) for l in range(4)]
        assert rank([[lam(B(v,w)) for w in basis] for v in basis],p)==8*d
        # Additional trace-pairing characters: verify rank factorization.
        for _ in range(3):
            R=[[rng.randrange(p) for _ in range(4)] for _ in range(4)]
            def l2(z): return trace(mul(R,z,p),p)
            mr=rank([[l2(D(u,v)) for v in U] for u in U],p)
            assert rank([[l2(B(v,w)) for w in basis] for v in basis],p)==2*d*mr
        def rand_v(): return [[rng.randrange(p) for _ in range(4)] for _ in range(n)]
        def rand_z():
            z=zero(4,4)
            for a in z_basis: z=add(z,scale(a,rng.randrange(p),p),p)
            return z
        def rand_p(): return (rand_v(),rand_z())
        def prod(x,y):
            v,z=x; w,s=y
            return (add(v,w,p),add(add(z,s,p),scale(B(v,w),inv2,p),p))
        def neg(x): return (scale(x[0],-1,p),scale(x[1],-1,p))
        ident=(zero(n,4),zero(4,4))
        def act(h,x): return ([mv(A[h],u,p) for u in x[0]],conjugate(h,x[1]))
        def gp(g,f):
            x,h=g; y,k=f
            return prod(x,act(h,y)),compose(h,k)
        def gi(g):
            x,h=g; k=pinv(h)
            return act(k,neg(x)),k
        for _ in range(10):
            x,y,z=rand_p(),rand_p(),rand_p(); h,k,l=(rng.choice(H) for _ in range(3))
            assert prod(prod(x,y),z)==prod(x,prod(y,z))
            assert prod(x,neg(x))==ident
            assert prod(prod(prod(x,y),neg(x)),neg(y))==(zero(n,4),B(x[0],y[0]))
            assert act(h,prod(x,y))==prod(act(h,x),act(h,y))
            a,b,c=(x,h),(y,k),(z,l)
            assert gp(gp(a,b),c)==gp(a,gp(b,c))
            assert gp(a,gi(a))==(ident,ID) and gp(gi(a),a)==(ident,ID)
            checked+=1
    print(f'p={p}: W faithful, fixed spaces zero, Z dimension 9 and spanned; 6 parameter pairs, 18 additional character rank checks, {checked} group-law samples passed')


def block_identity(p):
    q=2; n=3*q
    for _ in range(12):
        X=[[rng.randrange(p) for _ in range(q)] for _ in range(q)]
        Y=[[rng.randrange(p) for _ in range(q)] for _ in range(q)]
        x=zero(n,n); y=zero(n,n); U=zero(n,n)
        for i in range(q):
            U[i][i]=1
            for j in range(q): x[i][q+j]=X[i][j]; y[q+i][2*q+j]=Y[i][j]
        U=add(add(U,x,p),y,p)
        target=mul(X,Y,p)
        def extract(M): return [r[2*q:] for r in M[:q]]
        power=U
        for k in range(2,9):
            power=mul(power,U,p)
            assert extract(power)==target
        assert mul(y,x,p)==zero(n,n)
        # Truncated mixed jets represented by four coefficient matrices.
        def jet_mul(a,b):
            a0,at,au,atu=a; b0,bt,bu,btu=b
            return (mul(a0,b0,p),add(mul(a0,bt,p),mul(at,b0,p),p),
                    add(mul(a0,bu,p),mul(au,b0,p),p),
                    add(add(mul(a0,btu,p),mul(atu,b0,p),p),add(mul(at,bu,p),mul(au,bt,p),p),p))
        Z=zero(n,n); I=eye(n)
        a0=eye(n)
        for i in range(n):
            for j in range(i+1,n): a0[i][j]=rng.randrange(p)
        a0i=inv(a0,p)
        J=(a0,mul(a0,x,p),mul(a0,y,p),Z)
        Jinv=(a0i,scale(mul(x,a0i,p),-1,p),scale(mul(y,a0i,p),-1,p),mul(add(mul(x,y,p),mul(y,x,p),p),a0i,p))
        assert jet_mul(J,Jinv)==(I,Z,Z,Z)==jet_mul(Jinv,J)
        assert extract(mul(Jinv[3],a0,p))==target
    print(f'characteristic {p}: 12 block-power and translated inverse-jet checks passed (powers 2 through 8)')


if __name__=='__main__':
    print('Fixed seed 20261202; exact finite-field arithmetic.')
    for p in (7,11,13): run_prime(p)
    for p in (2,3,5,7,11): block_identity(p)
    print('ALL CHECKS PASSED; finite identities only, not a proof of the asymptotic inputs.')
