"""Independent exact enumeration for hierarchical log-concave quota coupling.

Uses the previously verified kernel, but constructs its split tables from
hierarchical soft count constraints and checks against brute-force subset laws.
"""
from fractions import Fraction as F
from collections import defaultdict
from verify_exact import Node


class HierarchicalNode(Node):
    def __init__(self,weights,offset=0,depth=0):
        self.n = len(weights)
        self.offset = offset
        self.weights = tuple(weights)
        if self.n == 1:
            self.left = self.right = None
            self.e = (F(1),F(weights[0]))
            self.psi = (F(1),F(1))
            self.cdf = {}
            return
        m = self.n//2
        self.left = HierarchicalNode(weights[:m],offset,depth+1)
        self.right = HierarchicalNode(weights[m:],offset+m,depth+1)
        target = (offset+depth+1) % (self.n+1)
        base = 2+(offset+depth)%3
        self.psi = tuple(F(1,base**((q-target)**2)) for q in range(self.n+1))
        c = [F(0)]*(self.n+1)
        for i,a in enumerate(self.left.e):
            for j,b in enumerate(self.right.e):
                c[i+j] += a*b
        self.e = tuple(self.psi[q]*c[q] for q in range(self.n+1))
        self.cdf = {}
        for q in range(self.n+1):
            f = [F(0)]
            for j in range(self.left.n+1):
                k = q-j
                p = self.left.e[j]*self.right.e[k]/c[q] if 0<=k<=self.right.n else F(0)
                f.append(f[-1]+p)
            assert f[-1] == 1
            self.cdf[q] = tuple(f)
        for q in range(1,self.n):
            assert self.e[q]**2 >= self.e[q-1]*self.e[q+1]
        for q in range(self.n):
            for j in range(self.left.n+1):
                assert self.cdf[q+1][j+1] <= self.cdf[q][j+1]
                assert self.cdf[q][j] <= self.cdf[q+1][j+1]

    def mass(self,mask):
        if self.n == 1:
            return self.e[bool(mask)]
        leftmask = mask & (((1<<self.left.n)-1)<<self.offset)
        return self.psi[mask.bit_count()]*self.left.mass(leftmask)*self.right.mass(mask^leftmask)

    def law(self,q):
        result = {mask:self.mass(mask)/self.e[q] for mask in self.masks(q)}
        assert sum(result.values()) == 1
        return result


def verify_resize(weights):
    t = HierarchicalNode(weights)
    count = 0
    for q in range(t.n+1):
        for qp in range(t.n+1):
            got = defaultdict(F)
            for old,p in t.law(q).items():
                for new,r in t.resize(old,qp).items():
                    assert (old^new).bit_count() == abs(qp-q)
                    assert old & new == (old if qp>=q else new)
                    got[new] += p*r
            assert dict(got) == t.law(qp)
            count += 1
    return count


def verify_top_scale(weights,scale):
    t = HierarchicalNode(weights)
    cut = t.left.n
    amask = (1<<cut)-1
    changed = HierarchicalNode([w*scale if i<cut else w for i,w in enumerate(weights)])
    count = 0
    for s in range(t.n+1):
        oldlaw,newlaw = t.law(s),changed.law(s)
        pcount,qcount = defaultdict(F),defaultdict(F)
        for x,p in oldlaw.items():
            pcount[(x&amask).bit_count()] += p
        for y,p in newlaw.items():
            qcount[(y&amask).bit_count()] += p
        residual = {j:max(F(0),qcount[j]-pcount[j]) for j in pcount}
        tv = sum(residual.values())
        got = defaultdict(F)
        equal, replacements = F(0),F(0)
        for x,p in oldlaw.items():
            xa = x&amask
            xb = x^xa
            j = xa.bit_count()
            stay = min(F(1),qcount[j]/pcount[j])
            kernel = {j:stay}
            if tv:
                for jp,r in residual.items():
                    kernel[jp] = kernel.get(jp,F(0))+(1-stay)*r/tv
            for jp,r in kernel.items():
                if not r:
                    continue
                assert (jp-j)*(scale-1) >= 0
                for ya,pa in t.left.resize(xa,jp).items():
                    for yb,pb in t.right.resize(xb,s-jp).items():
                        y = ya|yb
                        prob = p*r*pa*pb
                        got[y] += prob
                        equal += prob*(x==y)
                        replacements += prob*((x^y).bit_count()//2)
        assert dict(got) == newlaw
        assert equal == 1-tv
        mean_old = sum(j*p for j,p in pcount.items())
        mean_new = sum(j*p for j,p in qcount.items())
        assert replacements == abs(mean_new-mean_old)
        count += 1
    return count


if __name__ == '__main__':
    resize_cases = sum(verify_resize(list(range(1,n+1))) for n in range(1,7))
    tilt_cases = sum(verify_top_scale(list(range(1,n+1)),scale)
                     for n in range(2,7) for scale in (F(1,3),F(1),F(2),F(7)))
    print({'exact_hierarchical_resize_cases':resize_cases,
           'exact_hierarchical_top_tilt_cases':tilt_cases,
           'status':'PASS'})
