"""Exact checks with independently recomputed matrices, plus charge stress."""
import random
from reference import MidpointInverse, gauss


def identity(n):
    return tuple(tuple(int(i==j) for j in range(n)) for i in range(n))


def altered(a, i, j, d, p):
    out = [list(row) for row in a]
    out[i][j] = (out[i][j]+d) % p
    return tuple(map(tuple, out))


def exercise(seed, n, p, B, b, ops, pattern):
    rng = random.Random(seed)
    a = identity(n)
    for _ in range(n*n):
        c = altered(a, rng.randrange(n),rng.randrange(n),rng.randrange(p),p)
        try: gauss(c,p)
        except ValueError: continue
        a=c
    idx = MidpointInverse(a,p,B,b)
    matrices=[a]; inverses=[gauss(a,p)]
    last=0; accepted=0; queries=0; rejected=0; noops=0
    def check(v):
        nonlocal queries
        inv,det=inverses[v]
        assert idx.determinant(v)==det
        for i in range(n):
            for j in range(n):
                assert idx.inverse_entry(v,i,j)==inv[i][j], (seed,pattern,v,i,j)
                queries+=1
    for t in range(ops):
        if pattern=='chain': v=last
        elif pattern=='comb':
            # Long stem interspersed with siblings forked near its end.
            v=last if t%5==0 else rng.randrange(max(0,last-2*B),last+1)
        elif pattern=='replay':
            v=last if t<4*B else min(2*B-1,len(matrices)-1)
        elif pattern=='star': v=0
        else: v=rng.randrange(len(matrices)) if rng.random()<0.7 else last
        i,j,d=rng.randrange(n),rng.randrange(n),rng.randrange(p)
        before=(len(idx.versions),len(idx.coarse),len(idx.fine))
        c=altered(matrices[v],i,j,d,p)
        try: expected=gauss(c,p)
        except ValueError: expected=None
        w=idx.add(v,i,j,d)
        if expected is None:
            assert w is None
            assert before==(len(idx.versions),len(idx.coarse),len(idx.fine))
            rejected+=1
        elif d==0:
            assert w==v
            assert before==(len(idx.versions),len(idx.coarse),len(idx.fine))
            noops+=1
        else:
            assert w==len(matrices)
            matrices.append(c); inverses.append(expected); last=w; accepted+=1
            check(w)
        check(v); check(rng.randrange(len(matrices)))
        assert (len(idx.coarse)-1)*B == len(idx.charges['coarse']) <= accepted
        assert (len(idx.fine)-1)*b == len(idx.charges['fine']) <= accepted
        for level,h in [(idx.coarse,B),(idx.fine,b)]:
            for u in (last,v,rng.randrange(len(matrices))):
                assert len(idx._nearest(u,level)[1]) < 2*h
    for v in range(len(matrices)): check(v)
    print(f'{pattern:7s} n={n:2d} p={p:3d} B={B:2d} b={b:2d} accepted={accepted:4d} rejected={rejected:3d} noops={noops:3d} coarse={len(idx.coarse)-1:3d} fine={len(idx.fine)-1:3d} rebases={idx.rebases:3d} entry_checks={queries}')
    return accepted,rejected,noops,queries,idx.rebases


def main():
    totals=[0]*5
    cases=[(1,5,101,8,3,340,'chain'),(2,5,7,7,2,400,'comb'),
           (3,4,5,6,2,350,'replay'),(4,4,7,6,2,200,'star'),
           (5,6,101,9,4,500,'random'),(6,3,2,4,1,500,'random'),
           (7,2,3,1,1,250,'chain'),(8,5,13,5,5,320,'comb')]
    for args in cases:
        r=exercise(*args); totals=[x+y for x,y in zip(totals,r)]
    assert totals[1]>0 and totals[2]>0 and totals[4]>0
    # Smallest explicit singularity and rejection/recovery test.
    z=MidpointInverse(((1,),),7,2,1)
    assert z.add(0,0,0,6) is None
    u=z.add(0,0,0,1)
    assert z.determinant(u)==2 and z.inverse_entry(u,0,0)==4
    print('TOTAL accepted=%d rejected=%d noops=%d entry_checks=%d rebases=%d' % tuple(totals))
    print('PASS: all independent inverse/determinant, branching, rejection and charging checks.')

if __name__=='__main__': main()
