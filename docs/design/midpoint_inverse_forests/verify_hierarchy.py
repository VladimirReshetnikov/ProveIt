from hierarchy import HierarchicalInverse
from reference import gauss
from verify import identity,altered
import random
from fractions import Fraction as F

def run(seed,p,radii,pattern,ops):
    rng=random.Random(seed); n=5; a=identity(n); h=HierarchicalInverse(a,p,radii)
    matrices=[a]; truth=[gauss(a,p)]; last=0; checks=0; rejected=0; noops=0
    def check(v):
        nonlocal checks
        c,d=truth[v]; assert h.determinant(v)==d
        for i in range(n):
            for j in range(n):
                assert h.inverse_entry(v,i,j)==c[i][j],(seed,v,i,j)
                checks+=1
    for t in range(ops):
        if pattern=='chain': v=last
        elif pattern=='replay': v=last if t<6*radii[0] else min(2*radii[0]-1,last)
        elif pattern=='comb': v=last if t%3 else rng.randrange(max(0,last-4*radii[0]),last+1)
        else: v=rng.randrange(len(matrices)) if t%3 else last
        i,j,d=rng.randrange(n),rng.randrange(n),rng.randrange(p)
        c=altered(matrices[v],i,j,d,p)
        try: answer=gauss(c,p)
        except ValueError: answer=None
        before=(len(h.versions),tuple(map(len,h.marks)))
        w=h.add(v,i,j,d)
        if answer is None: assert w is None; rejected+=1
        elif not d: assert w==v; noops+=1
        else:
            assert w==len(matrices); matrices.append(c); truth.append(answer); last=w; check(w)
        if answer is None or not d: assert before==(len(h.versions),tuple(map(len,h.marks)))
        check(v); check(rng.randrange(len(matrices)))
        for lev,r in enumerate(radii):
            assert (len(h.marks[lev])-1)*r==len(h.charges[lev])<=len(matrices)-1
            for u in (v,last,rng.randrange(len(matrices))): assert len(h.nearest(u,lev)[1])<2*r
    for v in range(len(matrices)): check(v)
    # Every materialized mark, including old ones, has exact entries.
    for lev,marks in enumerate(h.marks):
        for v in marks:
            for i in range(n):
                for j in range(n):
                    assert h.entry(lev,v,i,j)==truth[v][0][i][j]; checks+=1
    print(f'{pattern:7s} p={p:3d} radii={radii} accepted={len(matrices)-1} rejected={rejected} noops={noops} marks={[len(m)-1 for m in h.marks]} rebases={h.rebases} entry_checks={checks}')
    return len(matrices)-1,rejected,noops,checks,h.rebases

def bound_check():
    u=F(4,5); r=[u,F(13,20),F(5,9),F(41,80)]; T=F(21,16)
    def mm(x,y,z):
        x,y,z=sorted((x,y,z),reverse=True)
        return x+y+max(F(0),(x+y)*z-x*y)**2/(4*x*y*z)
    vals=[mm(1,u,1)-u]+[mm(1,u,a)-b for a,b in zip(r,r[1:])]+[u+r[-1],2*r[-1]]
    space=[2-u]+[1+a-b for a,b in zip(r,r[1:])]+[2*r[-1]]
    assert max(vals)==T and max(space)==F(6,5)
    print('Exact rational time exponents:',', '.join(map(str,vals)))
    print('Exact rational retained-space exponents:',', '.join(map(str,space)))

if __name__=='__main__':
    bound_check(); totals=[0]*5
    cases=[(10,101,(12,7,4,2),'chain',400),(11,7,(12,7,4,2),'comb',500),(12,5,(10,6,3,1),'replay',500),(13,11,(9,6,3,2),'random',500),(14,3,(2,2,1,1),'chain',300),(15,101,(6,4,3,2,1),'comb',350)]
    for args in cases: totals=[x+y for x,y in zip(totals,run(*args))]
    print('TOTAL hierarchy accepted=%d rejected=%d noops=%d entry_checks=%d rebases=%d'%tuple(totals))
    print('PASS: hierarchy and exact rational exponent checks.')
