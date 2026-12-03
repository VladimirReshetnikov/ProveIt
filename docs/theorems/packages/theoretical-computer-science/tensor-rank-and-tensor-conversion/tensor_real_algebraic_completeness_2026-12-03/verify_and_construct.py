#!/usr/bin/env python3
"""Exact sparse polynomial/tensor compiler and finite regression tests.

No external dependencies. Monomials are sorted tuples of zero-based leaf
indices, repeated for powers. Integers are coefficient multiplicities, not
field values. Run `python verify_and_construct.py --help` for examples.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product, combinations
from math import isqrt
import argparse
import json
from pathlib import Path


def add(*polys):
    out = Counter()
    for p in polys:
        out.update(p)
    return {m: c for m, c in out.items() if c}


def scale(p, c):
    return {m: v*c for m, v in p.items() if v*c}


def mul(p, q):
    out = Counter()
    for m, c in p.items():
        for n, d in q.items():
            out[tuple(sorted(m+n))] += c*d
    return {m: c for m, c in out.items() if c}


def sq(p):
    return mul(p, p)


def v(i):
    return {(i,): 1}


def constant(c):
    return {(): c} if c else {}


def shift(i):
    return add(v(i), constant(-1))


def mass(p):
    return sum(abs(c) for c in p.values())


def degree(p):
    return max((len(m) for m in p), default=0)


def evaluate(p, x):
    ans = 0
    for m, c in p.items():
        for j in m:
            c *= x[j]
        ans += c
    return ans


def chain_penalty(n, ell):
    # In spectral coordinates, z_j = t_{n+j}-1.
    z = [shift(n+j) for j in range(ell+1)]
    return add(sq(add(scale(z[0], 2), constant(-1))),
               *(sq(add(scale(z[j+1], 4), scale(sq(z[j]), -1)))
                 for j in range(ell)))


def signed_chain(n, ell, Q=None):
    return add(scale(add(Q or {}, chain_penalty(n, ell)), 16),
               scale(sq(shift(n+ell)), -1))


def etr_penalty(n, equations):
    # variables x_i=(1+3(t_i-1))/2; input indices are 0-based
    Q = {}
    for eq in equations:
        op, *ix = eq
        expected = {'one': 1, 'add': 3, 'inv': 2}.get(op)
        if len(ix) != expected or any(not isinstance(i,int) or not 0 <= i < n for i in ix):
            raise ValueError(f'Bad equation: {eq}')
        u = [shift(i) for i in ix]
        if op == 'one':
            r = add(scale(u[0], 3), constant(-1))
        elif op == 'add':
            r = add(constant(1), scale(u[0],3), scale(u[1],3), scale(u[2],-3))
        else:
            r = add(mul(add(constant(1), scale(u[0],3)),
                        add(constant(1), scale(u[1],3))), constant(-4))
        Q = add(Q, sq(r))
    return Q


def mask(start, k):
    D = constant(1)
    for i,j in combinations(range(start, start+k+1), 2):
        D = mul(D, sq(add(v(i),scale(v(j),-1))))
    return D


def split(H):
    p = {m:c for m,c in H.items() if c>0}
    q = {m:-c for m,c in H.items() if c<0}
    return add(p,constant(2)), add(q,constant(2))


def compile_etr(n, equations, k=2):
    n=max(n,2)  # padding to apply minimum theorem
    if k == 'growing':
        k=isqrt((n+len(equations)+16).bit_length()-1)
    if not isinstance(k,int) or k<2:
        raise ValueError('k must be at least 2')
    H=max(400*len(equations),6*n,1)
    h=(H-1).bit_length()
    ell=5*n+h+10
    P=signed_chain(n,ell,etr_penalty(n,equations))
    r0=n+ell+1
    V=mask(r0,k)
    signed=mul(P,V)
    p,q=split(signed)
    return {'n':n,'m':len(equations),'ell':ell,'k':k,'leaves':r0+k+1,
            'p':p,'q':q,'P':P,'H':signed}


def branches(p):
    for m,c in sorted(p.items()):
        assert c>=0
        for _ in range(c):
            yield m


def stats(p):
    return {'branches':sum(p.values()),'nonzeros':sum(c*(1<<len(m)) for m,c in p.items()),
            'degree':degree(p)}


def dims_for(m,r):
    # party indices: hub=0, leaves=1..r, anchor=r+1
    a=Counter(m)
    return [1<<len(m)] + [1<<a[i] for i in range(r)] + [1]


def sparse_tensor(p,r,limit=1_000_000):
    """Explicit labeled nonzero tuples (implicit value 1), plus local dims.
    Coordinates are zero-based; guard against accidental giant materialization.
    """
    if stats(p)['nonzeros']>limit:
        raise ValueError('Explicit support exceeds --max-nonzeros; use branch encoding')
    dims=[0]*(r+2)
    support=[]
    for m in branches(p):
        d=dims_for(m,r)
        # m sorted, so each leaf occupies a contiguous chunk of the hub bits.
        occ=Counter(m)
        for hub in range(1<<len(m)):
            ids=[hub+dims[0]]
            pos=0
            for i in range(r):
                ids.append(dims[i+1]+((hub>>pos)&((1<<occ[i])-1)))
                pos+=occ[i]
            ids.append(dims[-1])
            support.append(ids)
        dims=[x+y for x,y in zip(dims,d)]
    assert len(support)==stats(p)['nonzeros']
    return {'dimensions':dims,'support':support}


def profiles(p, groups):
    # groups is a group number for every original party, including hub/anchor.
    out=Counter()
    for m,c in p.items():
        out[tuple(sorted(groups[i+1] for i in m))]+=c
    return {m:c for m,c in out.items() if c}


def partitions(n,k):
    """All restricted-growth labelings with at most k nonempty groups."""
    def rec(pref,mx):
        if len(pref)==n:
            yield tuple(pref)
            return
        for j in range(min(mx+1,k-1)+1):
            yield from rec(pref+[j],max(mx,j))
    yield from rec([0],0)


def check_grouped_permutation(p,q,r,groups):
    """Construct and check an actual bijection on the grouped active supports.

    Match branch IDs by profile, canonicalize wire bits by destination group,
    then map grouped coordinates using this common labeling. Unused ambient
    basis coordinates can be bijected because dimensions agree.
    """
    P=sparse_tensor(p,r)
    Q=sparse_tensor(q,r)
    assert P['dimensions']==Q['dimensions']
    b=max(groups)+1
    sides=[[i for i,j in enumerate(groups) if j==g] for g in range(b)]
    hg=groups[0]
    def canonicalize(poly,tensor):
        counters=Counter()
        off=[0]*(r+2)
        canonical_maps=[{} for _ in sides]
        inv=[{} for _ in sides]
        canonical_support=set()
        cur=0
        for m in branches(poly):
            profile=tuple(sorted(groups[i+1] for i in m))
            j=counters[profile]
            counters[profile]+=1
            tag=(profile,j)
            ordered=sorted(range(len(m)),key=lambda w: (groups[m[w]+1],w))
            for h in range(1<<len(m)):
                row=tensor['support'][cur]
                cur+=1
                bits=[(h>>w)&1 for w in range(len(m))]
                labels=[]
                for g,side in enumerate(sides):
                    raw=tuple(row[i] for i in side)
                    if g==hg:
                        key=(tag,tuple(bits[w] for w in ordered))
                    else:
                        key=(tag,tuple(bits[w] for w in ordered if groups[m[w]+1]==g))
                    assert raw not in canonical_maps[g] or canonical_maps[g][raw]==key
                    assert key not in inv[g] or inv[g][key]==raw
                    canonical_maps[g][raw]=key
                    inv[g][key]=raw
                    labels.append(key)
                canonical_support.add(tuple(labels))
            off=[x+y for x,y in zip(off,dims_for(m,r))]
        assert cur==len(tensor['support']) and off==tensor['dimensions']
        return canonical_support,canonical_maps,inv
    A,am,ai=canonicalize(p,P)
    B,bm,bi=canonicalize(q,Q)
    assert A==B
    assert all(set(am[g].values())==set(bi[g]) for g in range(b))
    for g in range(b):
        mapped={raw:bi[g][key] for raw,key in am[g].items()}
        assert len(mapped)==len(set(mapped.values()))
    # Explicitly check image of each P support tuple belongs to Q support.
    image=set()
    for row in P['support']:
        image.add(tuple(bi[g][am[g][tuple(row[i] for i in side)]]
                        for g,side in enumerate(sides)))
    actual={tuple(tuple(row[i] for i in side) for side in sides) for row in Q['support']}
    assert image==actual
    return len(image)


def polynomial_json(p):
    return [{'wires':list(m),'multiplicity':c} for m,c in sorted(p.items())]


def export_pair(p,q,r,out,explicit=False,limit=1_000_000,meta=None):
    data={'encoding':'zero-based leaves, hub party 0, anchor last; implicit nonzero value 1',
          'leaves':r,'source_branches':polynomial_json(p),'target_branches':polynomial_json(q),
          'source_stats':stats(p),'target_stats':stats(q),'metadata':meta or {}}
    if explicit:
        data['source_tensor']=sparse_tensor(p,r,limit)
        data['target_tensor']=sparse_tensor(q,r,limit)
    Path(out).write_text(json.dumps(data,separators=(',',':'))+'\n')


def self_test(example_path=None):
    print('Exact finite regression checks; not a proof of the imported theorems.')
    # Formula for the true chain and negative witness, with manageable fractions.
    for ell in range(0,7):
        d=[F(1,2)]
        for _ in range(ell):
            d.append(d[-1]**2/4)
        assert d[-1]==F(1,2**(3*2**ell-2))
        x=[1+y for y in d]
        P=signed_chain(0,ell)
        assert degree(P)<=4 and evaluate(P,x)==-d[-1]**2
    print('PASS: exact chain identity and negative value, lengths 0..6')
    # Small grid: check implications at every negative point (grid misses
    # some tiny regions, so add exact and perturbed witnesses).
    tested=negative=0
    for ell in (0,1,2):
        P=signed_chain(0,ell)
        delta=F(1,2**(3*2**ell-2))
        exact=[F(1,2**(3*2**j-2)) for j in range(ell+1)]
        cases=list(product([F(i,8) for i in range(9)],repeat=ell+1))
        cases += [tuple(exact),tuple(exact[:-1]+[delta*F(17,16)])]
        for z in cases:
            tested+=1
            if evaluate(P,[1+a for a in z])<0:
                negative+=1
                assert 0<z[-1]<2*delta
    print(f'PASS: chain bound on {tested} rational grid/witness cases ({negative} negative)')
    # Verify shifted residuals directly, including repetitions.
    equations=[['one',0],['add',0,0,1],['inv',1,2]]
    Q=etr_penalty(3,equations)
    x=[F(1),F(2),F(1,2)]
    t=[1+(2*a-1)/3 for a in x]
    assert evaluate(Q,t)==0
    for u in product([F(0),F(1,3),F(1)],repeat=3):
        residual=(3*u[0]-1)**2+(1+6*u[0]-3*u[1])**2+((1+3*u[1])*(1+3*u[2])-4)**2
        assert evaluate(Q,[1+a for a in u])==residual
    print('PASS: ETR-INV residual polynomials on 27 rational points and exact solution')
    # Full compiler with certified length; do not evaluate giant exact delta.
    comp=compile_etr(3,equations,k=2)
    assert degree(comp['P'])<=4 and degree(comp['H'])<=10
    assert add(comp['p'],scale(comp['q'],-1))==comp['H']
    assert comp['p'].get((),0)>=2 and comp['q'].get((),0)>=2
    print('PASS: full compiler with ell=%d, source %s, target %s' %
          (comp['ell'],stats(comp['p']),stats(comp['q'])))
    # Polynomial substitution on all partitions for small masks k=2,3.
    for k in (2,3):
        r=k+2
        H=mul(add(v(0),constant(-3)),mask(1,k))
        p,q=split(H)
        count=0
        for groups in partitions(r+2,k):
            assert profiles(p,groups)==profiles(q,groups)
            count+=1
        print(f'PASS: exact grouped profiles for all {count} partitions into at most {k} groups')
    # A small explicit negative example, preserving all bipartition arrays.
    r=3
    H=scale(mask(0,2),-1)
    p,q=split(H)
    assert evaluate(H,[F(1),F(3,2),F(2)])==-F(1,16)
    assert stats(p)['nonzeros']==stats(q)['nonzeros']
    count=0
    for groups in partitions(r+2,2):
        if max(groups)==1:
            check_grouped_permutation(p,q,r,groups)
            count+=1
    print(f'PASS: explicit grouped support permutations for every {count} bipartition; {stats(p)}')
    if example_path:
        export_pair(p,q,r,example_path,explicit=True,
                    meta={'strict_witness':['1','3/2','2'],'p_minus_q':'-1/16','k':2})
        print(f'Wrote explicit example: {example_path}')
    print('ALL CHECKS PASSED')


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--test',action='store_true',help='Run exact regression checks')
    parser.add_argument('--example',help='Export a small explicit negative example during tests')
    parser.add_argument('--input',help='JSON: {"n": 3,"equations":[["one",0],["add",0,0,1],["inv",1,2]]}')
    parser.add_argument('--output',help='Output JSON for the compiler')
    parser.add_argument('--k',default='2',help='Grouping limit (integer >=2 or growing)')
    parser.add_argument('--explicit',action='store_true',help='Materialize every nonzero, rather than branch multiplicities')
    parser.add_argument('--max-nonzeros',type=int,default=1_000_000)
    args=parser.parse_args()
    if args.test or not args.input:
        self_test(args.example)
    if args.input:
        if not args.output:
            parser.error('--input requires --output')
        data=json.loads(Path(args.input).read_text())
        k=args.k if args.k=='growing' else int(args.k)
        if data['n']<1: parser.error('n must be positive')
        comp=compile_etr(data['n'],data['equations'],k)
        export_pair(comp['p'],comp['q'],comp['leaves'],args.output,args.explicit,args.max_nonzeros,
                    {j:comp[j] for j in ('n','m','ell','k')})
        print('Compiled:',stats(comp['p']),stats(comp['q']))


if __name__=='__main__':
    main()
