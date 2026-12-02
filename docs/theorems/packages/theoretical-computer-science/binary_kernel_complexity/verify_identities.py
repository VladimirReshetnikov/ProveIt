#!/usr/bin/env python3
"""Exact symbolic checks and small finite-field tests; not a proof of spectral inputs.
Requires Python 3.10+ and SymPy. No network access required.
"""
import itertools
import random
import sympy as sp

I = sp.eye(2)
L = sp.Matrix([[1, 0], [1, 1]])
P = sp.Matrix([[0, 1], [1, 0]])
t, u, q, a, b = sp.symbols('t u q a b')
A = sp.Matrix([[1, 1], [1, 1+t]])
D = sp.diag(1, t)

def same(X, Y, mod=None):
    assert X.shape == Y.shape
    for e in X-Y:
        e = sp.cancel(e)
        n, den = sp.fraction(e)
        if mod is None:
            assert sp.expand(n) == 0, e
        else:
            variables = sorted((n.free_symbols | den.free_symbols), key=str)
            if variables:
                assert not sp.Poly(den, *variables, modulus=mod).is_zero, e
                assert sp.Poly(n, *variables, modulus=mod).is_zero, e
            else:
                assert int(n) % mod == 0 and int(den) % mod != 0, e

def phase_symbolic():
    S = sp.Matrix([[1, 1/t], [0, 1]])
    H = sp.Matrix([[1, 1], [0, 1+t]])
    same(S*sp.diag(1, 1+t)*S.inv(), H)
    same(L*H.subs(t, 0)*L.inv(), P, mod=2)
    same(A, L*D*L.T)
    E = sp.diag(1, -1)
    same(A.inv().T, E*P*A*P*E/t)
    K = L*S
    phase = sp.diag(1, 1, 1, 1+t)
    left = sp.kronecker_product(I, K)
    right = sp.kronecker_product(K, I)
    c1 = sp.diag(I, L*H*L.inv())
    swap = sp.zeros(4)
    for x, y in itertools.product(range(2), repeat=2):
        swap[2*y+x, 2*x+y] = 1
    c2 = swap*c1*swap
    same(left*phase*left.inv(), c1)
    same(right*phase*right.inv(), c2)
    cnot = sp.zeros(4)
    cnot_reverse = sp.zeros(4)
    for x, y in itertools.product(range(2), repeat=2):
        cnot[2*x+(x^y), 2*x+y] = 1
        cnot_reverse[2*(x^y)+y, 2*x+y] = 1
    same(c1.subs(t, 0), cnot, mod=2)
    same(c2.subs(t, 0), cnot_reverse, mod=2)
    same(cnot_reverse*cnot, cnot*swap, mod=2)
    R = sp.diag(u, 1)*L.inv()
    same(R*P*R.inv(), sp.Matrix([[1, u], [0, 1]]), mod=2)
    target = sp.diag(I, sp.Matrix([[1, u], [0, 1]]))*swap
    same(sp.kronecker_product(I, R)*cnot*swap*sp.kronecker_product(R.inv(), I), target, mod=2)
    same(target.subs(u, 0), swap, mod=2)
    print('PASS: two-phase conjugations, two successive characteristic-two specializations, and inverse-transpose equivalence')

def kernel_symbolic():
    B = sp.Matrix([[1, 1], [1, q]])
    expected = sp.Matrix([[1-1/q, 0], [q-1/q, q-1]])
    same(B*sp.diag(-1/q, 1)*P*B, expected)
    H = B.subs(q, -1)
    same(H*sp.diag(1, u)*H, sp.Matrix([[1+u, 1-u], [1-u, 1+u]]))
    same(sp.Matrix([[1, 0], [a, 1]])*sp.Matrix([[1, 0], [b, 1]]), sp.Matrix([[1, 0], [a+b, 1]]))
    # Gram identity with different lists; the matrix is not required to be orthogonal.
    U1 = I.row_join(A)
    U2 = I.row_join(A.inv().T)
    same(U1.T*U2, I.row_join(A.inv().T).col_join(A.T.row_join(I)))
    print('PASS: two-use dense reduction, exceptional Walsh factorization, triangular reduction, and dual-list Gram identity')

# Field representation for prime fields and F_4 = F_2[w]/(w^2+w+1).
class Field:
    def __init__(self, q): self.q = q
    def add(self, a, b): return a^b if self.q == 4 else (a+b)%self.q
    def neg(self, a): return a if self.q == 4 else (-a)%self.q
    def mul(self, a, b):
        if self.q != 4: return a*b%self.q
        z=0
        for i in range(2):
            if (b>>i)&1: z ^= a<<i
        if z&4: z ^= 7
        return z
    def power(self, a, n):
        z=1
        for _ in range(n): z=self.mul(z,a)
        return z
    def total(self, xs):
        z=0
        for x in xs: z=self.add(z,x)
        return z
    def inv(self, a):
        assert a != 0
        return self.power(a, self.q-2)

def subsets(S):
    A=S
    while True:
        yield A
        if A == 0: break
        A=(A-1)&S

def zeta(f, d, F, inverse=False):
    out=list(f)
    for i in range(d):
        for S in range(1<<d):
            if S&(1<<i):
                x=out[S^(1<<i)]
                out[S]=F.add(out[S], F.neg(x) if inverse else x)
    return out

def direct(f,g,d,F, kind):
    N=1<<d
    if kind=='disjoint':
        return [F.total(F.mul(f[A],g[S^A]) for A in subsets(S)) for S in range(N)]
    out=[0]*N
    for A,B in itertools.product(range(N), repeat=2):
        S = (A|B) if kind=='union' else (A&B)
        out[S]=F.add(out[S],F.mul(f[A],g[B]))
    return out

def ranked(f,g,d,F):
    N=1<<d
    fr=[zeta([v if S.bit_count()==k else 0 for S,v in enumerate(f)],d,F) for k in range(d+1)]
    gr=[zeta([v if S.bit_count()==k else 0 for S,v in enumerate(g)],d,F) for k in range(d+1)]
    pr=[zeta([F.total(F.mul(fr[a][S],gr[k-a][S]) for a in range(k+1)) for S in range(N)],d,F,inverse=True) for k in range(d+1)]
    return [pr[S.bit_count()][S] for S in range(N)]

def finite():
    rng=random.Random(261201)
    cases=0
    for q0 in (2,3,4,5,7):
        F=Field(q0)
        for d in range(1,6):
            N=1<<d
            for _ in range(12):
                f=[rng.randrange(q0) for _ in range(N)]
                g=[rng.randrange(q0) for _ in range(N)]
                zf=zeta(f,d,F)
                assert zf==[F.total(f[A] for A in subsets(S)) for S in range(N)]
                assert zeta(zf,d,F,inverse=True)==f
                zg=zeta(g,d,F)
                union=zeta([F.mul(x,y) for x,y in zip(zf,zg)],d,F,inverse=True)
                assert union==direct(f,g,d,F,'union')
                # Complement exchanges union and intersection.
                assert direct(f[::-1],g[::-1],d,F,'union')[::-1]==direct(f,g,d,F,'intersection')
                assert ranked(f,g,d,F)==direct(f,g,d,F,'disjoint')
                assert direct(f,[1]*N,d,F,'disjoint')==zf
                for v in range(1,q0):
                    onev=F.add(1,v)
                    if onev==0: continue
                    gv=[F.power(v,S.bit_count()) for S in range(N)]
                    ratio=F.mul(onev,F.inv(v))
                    scaled=zeta([F.mul(x,F.power(ratio,S.bit_count())) for S,x in enumerate(f)],d,F)
                    scaled=[F.mul(x,F.power(v,S.bit_count())) for S,x in enumerate(scaled)]
                    assert scaled==direct(f,gv,d,F,'union')
                cases+=1
    print(f'PASS: {cases} randomized exact small convolution instances over F_2,F_3,F_4,F_5,F_7; dimensions 1..5')

if __name__ == '__main__':
    phase_symbolic()
    kernel_symbolic()
    finite()
    print('All identity checks passed. No asymptotic or spectral premise has been machine-verified.')
