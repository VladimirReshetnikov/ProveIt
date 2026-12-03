"""Exact reference checks; no imported subexponential counting engine.

All computations use Fraction or integers. The barrier routine is the rational
algorithm in the manuscript (optional short run for invariant checks).
"""
from fractions import Fraction as F
from itertools import product, combinations
from collections import Counter
from math import ceil
import random


def eye(n): return [[F(i == j) for j in range(n)] for i in range(n)]
def zero(n): return [[F(0) for _ in range(n)] for _ in range(n)]
def add(A,B): return [[a+b for a,b in zip(r,s)] for r,s in zip(A,B)]
def scale(A,t): return [[a*t for a in r] for r in A]
def matmul(A,B): return [[sum(a*b for a,b in zip(r,c)) for c in zip(*B)] for r in A]
def tr(A): return sum(A[i][i] for i in range(len(A)))
def quad(v,A): return sum(v[i]*A[i][j]*v[j] for i in range(len(v)) for j in range(len(v)))
def outer(v): return [[F(a*b) for b in v] for a in v]
def inv(A):
    n=len(A); C=[list(map(F,row))+I for row,I in zip(A,eye(n))]
    for i in range(n):
        j=next(j for j in range(i,n) if C[j][i]); C[i],C[j]=C[j],C[i]
        t=C[i][i]; C[i]=[x/t for x in C[i]]
        for j in range(n):
            if j!=i:
                t=C[j][i]; C[j]=[a-t*b for a,b in zip(C[j],C[i])]
    return [r[n:] for r in C]
def det(A):
    A=[list(map(F,row)) for row in A]; n=len(A); d=F(1)
    for i in range(n):
        j=next((j for j in range(i,n) if A[j][i]),None)
        if j is None:return F(0)
        if j!=i:A[i],A[j]=A[j],A[i];d=-d
        p=A[i][i];d*=p
        for j in range(i+1,n):
            t=A[j][i]/p
            for k in range(i+1,n): A[j][k]-=t*A[i][k]
    return d

def psd(A,strict=False):
    n=len(A)
    if strict: return all(det([r[:k] for r in A[:k]])>0 for k in range(1,n+1))
    return all(det([[A[i][j] for j in inds] for i in inds])>=0 for k in range(1,n+1) for inds in combinations(range(n),k))

def gram(vecs,weights):
    G=zero(len(vecs[0]))
    for b,w in zip(vecs,weights):G=add(G,scale(outer(b),w))
    return G


def rational_bss(vecs,weights,delta=F(1,4),short=None):
    """Full rank or rank-deficient input; exact small example reference."""
    d=len(vecs[0]); Q0=gram(vecs,weights)
    # Small-instance principal-rank selection (production: row elimination).
    inds=next((I for k in range(d,0,-1) for I in combinations(range(d),k)
               if det([[Q0[i][j] for j in I] for i in I])>0),None)
    if inds is None:return [F(0)]*len(vecs)
    V=[[b[i] for i in inds] for b in vecs]; r=len(inds); Q=gram(V,weights); D=zero(r)
    eta=delta/8; T=ceil(r/eta**2); u=r/eta; l=-u; grid=eta/(2*len(V)); totals=[F(0)]*len(V)
    def matrices(t,upper):
        return add(scale(Q,t),scale(D,-1)) if upper else add(D,scale(Q,-t))
    def potential(t,upper):return tr(matmul(inv(matrices(t,upper)),Q))
    steps=T if short is None else min(short,T)
    for step in range(steps):
        up=u+1+4*eta; lp=l+1
        iu=inv(matrices(up,True)); il=inv(matrices(lp,False))
        du=potential(u,True)-tr(matmul(iu,Q)); dl=tr(matmul(il,Q))-potential(l,False)
        assert du>0 and dl>0
        iu2=matmul(matmul(iu,Q),iu); il2=matmul(matmul(il,Q),il)
        U=[w*(quad(b,iu2)/du+quad(b,iu)) for b,w in zip(V,weights)]
        L=[w*(quad(b,il2)/dl-quad(b,il)) for b,w in zip(V,weights)]
        assert sum(U)<=1/(1+4*eta)+eta and sum(L)>=1-eta
        e=max(range(len(V)),key=lambda i:L[i]-U[i]); assert L[e]-U[e]>=eta/len(V)
        tau=grid*(U[e]//grid+1); assert 0<U[e]<tau<=L[e]
        amount=weights[e]/tau; totals[e]+=amount; D=add(D,scale(outer(V[e]),amount)); u,l=up,lp
        assert psd(matrices(u,True),True) and psd(matrices(l,False),True)
        assert potential(u,True)<=eta and potential(l,False)<=eta
    if short is None or steps==T:
        result=[t/T for t in totals]; Q1=gram(vecs,result)
        assert psd(add(Q1,scale(Q0,-(1-delta))))
        assert psd(add(scale(Q0,1+delta),scale(Q1,-1)))
        return result
    return None


def term_value(e,s):
    i,j,sigma,_=e; return int(s[i]*s[j]==sigma)

def compile_score(terms,n):
    """Build Boolean gate list for weighted parity score and cardinality."""
    # inputs 0..n-1; constants are separate gate nodes
    gates=[]
    def gate(op,*args):
        gates.append((op,args));return n+len(gates)-1
    z=gate('0'); one=gate('1')
    def indicator(i,j,sgn):
        a=one if i==0 else i-1; b=j-1
        q=gate('xor',a,b)
        return gate('not',q) if sgn==1 else q
    def sum_bits(terms):
        cols=[]
        for wire,w in terms:
            for j in range(w.bit_length()):
                if (w>>j)&1:
                    while len(cols)<=j:cols.append([])
                    cols[j].append(wire)
        def full(a,b,c):
            d=gate('xor',a,b); sm=gate('xor',d,c)
            cr=gate('or',gate('and',a,b),gate('and',c,d))
            return sm,cr
        j=0
        while j<len(cols):
            while len(cols[j])>=3:
                a,b,c=(cols[j].pop() for _ in range(3));sm,cr=full(a,b,c)
                cols[j].append(sm)
                if j+1==len(cols):cols.append([])
                cols[j+1].append(cr)
            j+=1
        carry=z;out=[]
        for col in cols:
            a,b=(col+[z,z])[:2]; sm,carry=full(a,b,carry);out.append(sm)
        return out+[carry]
    a=sum_bits([(indicator(i,j,sig),w) for i,j,sig,w in terms]);b=sum_bits([(i,1) for i in range(n)])
    return gates,a,b

def opval(op,args):
    if op=='0':return 0
    if op=='1':return 1
    if op=='not':return 1-args[0]
    if op=='xor':return args[0]^args[1]
    if op=='and':return args[0]&args[1]
    if op=='or':return args[0]|args[1]
    raise ValueError(op)

def run_gates(gates,inputs):
    v=list(inputs)
    for op,idx in gates:
        arg=[v[i] for i in idx];o=opval(op,arg)
        # Each consistency truth table forbids precisely all incorrect outputs.
        for candidate in (0,1):
            clauses=[]
            for row in product((0,1),repeat=len(idx)):
                wrong=1-opval(op,row)
                clauses.append(tuple(row)+(wrong,))
            assert (tuple(arg)+(candidate,) not in clauses)==(candidate==o)
        v.append(o)
    return v

def sat(bits,clauses): return all(any(bits[i]==b for i,b in C) for C in clauses)
def interp(values):
    """Exact monomial coefficients on integer grid 0,...,len(values)-1."""
    k=len(values); V=[[F(i**j) for j in range(k)] for i in range(k)]
    return [sum(a*b for a,b in zip(row,values)) for row in inv(V)]


def checks():
    # Full rank-one case, plus short exact barrier-invariant run on a signed,
    # rank-deficient, arbitrary-rational PSD matrix.
    vs=[[1,-1],[2,-2]]; w=[F(2,3),F(5,11)]
    ww=rational_bss(vs,w); assert sum(ww)>0
    print('Full rational BSS run: rank-one signed instance, all PSD checks passed.',flush=True)
    rational_bss([[1,1,0],[0,1,-1],[1,0,1]],[F(3,5),F(7,11),F(2,9)],short=32)
    print('32 exact rank-deficient barrier updates: invariant and grid checks passed.',flush=True)
    # Direct exact rounding and all-assignment approximation checks. A full
    # BSS run on a rank-one instance is used above; duplicate signed terms here
    # permit exact aggregation and therefore an exact (zero-error) sparsifier.
    rng=random.Random(20261201); states=0;instances=0;tails=0;interp_cases=0
    for rep in range(48):
        n=rng.randrange(1,6); raw=[]
        for _ in range(rng.randrange(1,12)):
            i,j=sorted(rng.sample(range(n+1),2)); raw.append((i,j,rng.choice((-1,1)),F(rng.randrange(1,10),rng.randrange(1,8))))
        compressed=Counter()
        for i,j,sg,w in raw:compressed[i,j,sg]+=w
        W=sum(w for *_,w in raw);eps=F(1,2);h=len(compressed);step=eps*W/(4*h);E=eps*W/2; C=F(-13,7)
        terms=[(i,j,sg,int(w//step)) for (i,j,sg),w in compressed.items()];A=sum(t[3] for t in terms)
        assert A<=4*h*(1+eps/4)/eps
        clauses=[tuple((i,rng.randrange(2)) for i in rng.sample(range(n),rng.randrange(1,min(3,n)+1))) for _ in range(rng.randrange(4))]
        gates,score,card=compile_score(terms,n); hist=Counter(); orig=[]; approx=[]
        for bits in product((0,1),repeat=n):
            s=(1,)+tuple(2*b-1 for b in bits)
            f=C+sum(w*term_value(e,s) for e in raw for w in [e[3]])
            # Same value from the signed Fourier coefficients.
            assert f==C+W/2+sum(w*sg*s[i]*s[j]/2 for i,j,sg,w in raw)
            j=sum(e[3]*term_value(e,s) for e in terms); g=C+step*j
            assert abs(f-g)<=E
            v=run_gates(gates,bits)
            assert sum(v[k]<<i for i,k in enumerate(score))==j
            assert sum(v[k]<<i for i,k in enumerate(card))==sum(bits)
            # Clause-vertex gadget: exactly one consistent tuple iff satisfied.
            for clause in clauses:
                domain=[row for row in product((0,1),repeat=len(clause)) if any(a==b for a,(_,b) in zip(row,clause))]
                assert sum(all(a==bits[i] for a,(i,_) in zip(row,clause)) for row in domain)==int(any(bits[i]==b for i,b in clause))
            if sat(bits,clauses):hist[j,sum(bits)]+=1;orig.append(f);approx.append(g)
            states+=1
        if orig:
            assert all(abs(a-b)<=E for a,b in zip(sorted(orig),sorted(approx)))
            for t in sorted(set(orig+approx)):
                assert sum(g>=t+E for g in approx)<=sum(f>=t for f in orig)<=sum(g>=t-E for g in approx);tails+=1
        # A smaller independent polynomial from the same hard constraints;
        # verifies actual bivariate evaluation/interpolation on its full grid.
        if rep<12:
            small=[(i,j,sg,w%3) for i,j,sg,w in terms[:3]]; D=sum(e[3] for e in small); expect=Counter()
            for bits in product((0,1),repeat=n):
                if sat(bits,clauses):
                    s=(1,)+tuple(2*b-1 for b in bits);expect[sum(e[3]*term_value(e,s) for e in small),sum(bits)]+=1
            grid=[]
            for z in range(D+1):
                ys=[]
                for y in range(n+1):
                    val=0
                    for bits in product((0,1),repeat=n):
                        s=(1,)+tuple(2*b-1 for b in bits);p=y**sum(bits)
                        for e in small:p*=z**(e[3]*term_value(e,s))
                        for clause in clauses:
                            p*=int(any(bits[i]==b for i,b in clause))
                        val+=p
                    ys.append(val)
                grid.append(interp(ys))
            for b in range(n+1):
                assert interp([row[b] for row in grid])==[expect[j,b] for j in range(D+1)]
            interp_cases+=1
        instances+=1
    print(f'{instances} seeded instances, {states} assignments, {tails} threshold checks, {interp_cases} bivariate interpolation checks: OK')
    # Independent exact polarization and row moment checks for the support barrier.
    for rep in range(20):
        n=rng.randrange(2,7); ss=list(product((-1,1),repeat=n)); D=zero(n)
        for i,j in combinations(range(n),2):
            D[i][j]=D[j][i]=F(rng.randrange(-5,6),rng.randrange(1,5))
        Qmax=max(abs(quad(v,D)) for v in ss)
        vals=[[sum(a*b for a,b in zip(row,y)) for row in D] for y in ss]
        Bmax=max(sum(map(abs,v)) for v in vals)
        assert Bmax<=2*Qmax
        for i in range(n):
            eabs=sum(abs(v[i]) for v in vals)/len(ss)
            e2=sum(v[i]**2 for v in vals)/len(ss)
            e4=sum(v[i]**4 for v in vals)/len(ss)
            assert e2==sum(a*a for a in D[i]) and e4<=3*e2**2
            assert 3*eabs**2>=e2
    print('20 exact symmetric-matrix polarization and row-moment checks: OK')
    print('Finite checks only. No upstream fast counting backend was run.')

if __name__=='__main__': checks()
