"""Finite reference for digit-sum/CRT weighted counting. Slow DPLL backend only.
Variables in factor scopes are zero-based; CNF literals are signed one-based.
Tables are little-endian: entry sum(x[scope[j]]*2**j).
"""
from fractions import Fraction
from itertools import product
from math import prod


def bits(i, k):
    return tuple((i >> j) & 1 for j in range(k))


def index(vs):
    return sum(v << j for j, v in enumerate(vs))


def forbid(vs, vals):
    return tuple(-v if x else v for v, x in zip(vs, vals))


class Builder:
    def __init__(self, n, hard):
        self.n = n
        self.clauses = [tuple(c) for c in hard]

    def fresh(self):
        self.n += 1
        return self.n

    def gate(self, inputs, fn):
        """Inputs are positive variable IDs or zero (constant false)."""
        out = self.fresh()
        vs = sorted(set(inputs) - {0})
        for vals in product((0, 1), repeat=len(vs)):
            a = dict(zip(vs, vals)); a[0] = 0
            self.clauses.append(forbid(vs+[out], vals+(1-fn(*(a[v] for v in inputs)),)))
        return out

    def add(self, a, b):
        carry = 0
        out = []
        for j in range(max(len(a), len(b))):
            ins = (a[j] if j < len(a) else 0, b[j] if j < len(b) else 0, carry)
            out.append(self.gate(ins, lambda x,y,z: x^y^z))
            carry = self.gate(ins, lambda x,y,z: int(x+y+z >= 2))
        return out+[carry]

    def total(self, rows):
        rows = list(rows)
        while len(rows)>1:
            rows = [self.add(rows[j],rows[j+1]) if j+1<len(rows) else rows[j]
                    for j in range(0,len(rows),2)]
        return rows[0] if rows else []


def compile_mod(n, hard, factors, q, group_size=None):
    """Integer factors only. Return declared variables, base CNF, total wires, max exponent."""
    assert q >= 2
    ell = (q-1).bit_length()
    b = max(1,(ell-1).bit_length())
    t = b if group_size is None else group_size
    assert t>=1
    c = Builder(n, hard)
    rows=[]
    for start in range(0,len(factors),t):
        block=factors[start:start+t]
        scope=sorted({v for vs,_ in block for v in vs})
        digit=[c.fresh() for _ in range(b)]
        rows.append(digit)
        for vals in product((0,1), repeat=len(scope)):
            a=dict(zip(scope,vals))
            weight=prod(int(table[index(a[v] for v in vs)]) for vs,table in block)%q
            for j in range(1<<b):
                if j>=ell or not (weight>>j)&1:
                    c.clauses.append(forbid([v+1 for v in scope]+digit,vals+bits(j,b)))
    out=c.total(rows)
    return c.n,tuple(c.clauses),out,len(rows)*(ell-1)


def normalize(n, clauses):
    """Drop tautologies/duplicates, compact occurring variables; return free count."""
    cs=set()
    for c in clauses:
        v=set(c)
        assert all(0<abs(l)<=n for l in v)
        if any(-l in v for l in v): continue
        if not v: return None
        cs.add(tuple(sorted(v)))
    used=sorted({abs(l) for c in cs for l in c})
    mp={v:i+1 for i,v in enumerate(used)}
    return len(used), tuple(sorted(tuple((1 if l>0 else -1)*mp[abs(l)] for l in c) for c in cs)), n-len(used)


def slow_count(n, clauses):
    """Exact reference DPLL with unit propagation; not the upstream fast algorithm."""
    def assign(cs,l):
        return tuple(tuple(v for v in c if v!=-l) for c in cs if l not in c)
    def rec(cs,k):
        while True:
            if not cs: return 1<<k
            if () in cs: return 0
            unit=next((c[0] for c in cs if len(c)==1),None)
            if unit is None: break
            cs=assign(cs,unit); k-=1
        v=min(cs,key=len)[0]
        return rec(assign(cs,v),k-1)+rec(assign(cs,-v),k-1)
    z=normalize(n,clauses)
    if z is None:return 0
    N,cs,free=z
    return rec(cs,N)<<free


def residue(n, hard, factors, q, oracle=slow_count, group_size=None):
    N,cs,out,K=compile_mod(n,hard,factors,q,group_size)
    ans=0
    for a in range(K+1):
        if a >= (1<<len(out)): continue
        units=tuple((v if x else -v,) for v,x in zip(out,bits(a,len(out))))
        ans=(ans+oracle(N,cs+units)*pow(2,a,q))%q
    return ans


def clear(factors):
    denom=1; ints=[]
    for vs, table in factors:
        fs=tuple(map(Fraction,table))
        d=prod(x.denominator for x in fs)
        denom*=d
        ints.append((tuple(vs),tuple(int(x*d) for x in fs)))
    return ints,denom


def prime_powers(M):
    sieve=bytearray(b'\x01')*(M+1)
    sieve[:2]=b'\x00\x00'
    for p in range(2,M+1):
        if sieve[p]:
            if p*p<=M:sieve[p*p:M+1:p]=b'\x00'*((M-p*p)//p+1)
            q=p
            while q*p<=M:q*=p
            yield q


def weighted(n, hard, factors, oracle=slow_count):
    ints,d=clear(factors)
    B=n+sum(max(1,max(abs(a) for a in tab).bit_length()) for _,tab in ints)+2
    x,M=0,1
    for q in prime_powers(4*(B+1)):
        r=residue(n,hard,ints,q,oracle)
        x+=M*(((r-x)*pow(M,-1,q))%q)
        M*=q
        if M>1<<B:break
    assert M>1<<B
    if 2*x>M:x-=M
    return Fraction(x,d)


def brute(n, hard, factors):
    ans=Fraction(0)
    for xs in product((0,1),repeat=n):
        if all(any(xs[abs(l)-1]==int(l>0) for l in c) for c in hard):
            ans+=prod(Fraction(tab[index(xs[v] for v in vs)]) for vs,tab in factors)
    return ans


def interpolate(xs, ys):
    """Exact polynomial interpolation, coefficient order low to high."""
    out=[Fraction(0)]*len(xs)
    for j,x in enumerate(xs):
        p=[Fraction(1)]; d=1
        for k,z in enumerate(xs):
            if k==j:continue
            nxt=[Fraction(0)]*(len(p)+1)
            for i,a in enumerate(p):nxt[i]-=z*a;nxt[i+1]+=a
            p=nxt;d*=x-z
        for i,a in enumerate(p):out[i]+=Fraction(ys[j])*a/d
    return out


def complex_weighted(n, hard, factors, oracle=slow_count):
    """Gaussian rational factors as (real,imag) pairs. Return exact pair."""
    xs=list(range(len(factors)+1))
    ys=[weighted(n,hard,[(vs,tuple(Fraction(a)+x*Fraction(b) for a,b in tab))
                         for vs,tab in factors],oracle) for x in xs]
    coeff=interpolate(xs,ys)
    return (sum((1 if j%4==0 else -1)*c for j,c in enumerate(coeff) if j%2==0),
            sum((1 if j%4==1 else -1)*c for j,c in enumerate(coeff) if j%2==1))


def dimacs(n,clauses):
    return f'p cnf {n} {len(clauses)}\n'+''.join(' '.join(map(str,c))+' 0\n' for c in clauses)


def extension_weighted(n, hard, factors, p, h, oracle=slow_count):
    """Explicit F_p[T]/(h), with h monic; factor entries are coefficient tuples."""
    d=len(h)-1
    assert d>=1 and h[-1]%p==1
    D=(d-1)*len(factors)
    xs=list(range(D+1))
    ys=[weighted(n,hard,[(vs,tuple(sum((a%p)*x**j for j,a in enumerate(w)) for w in tab))
                         for vs,tab in factors],oracle) for x in xs]
    cs=interpolate(xs,ys)
    assert all(c.denominator==1 for c in cs)
    a=[int(c)%p for c in cs]+[0]*max(0,d-len(cs))
    for i in range(len(a)-1,d-1,-1):
        for j in range(d):a[i-d+j]=(a[i-d+j]-a[i]*h[j])%p
    return tuple(a[:d])
