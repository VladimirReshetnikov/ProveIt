"""Exact exhaustive research check for randomized-CDF quota coupling.

This is an independent verifier, not the efficient implementation.
All probabilities use Fraction; kernels are explicitly enumerated.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from collections import defaultdict


class Node:
    def __init__(self, weights, offset=0):
        self.n = len(weights)
        self.offset = offset
        self.weights = tuple(weights)
        if self.n == 1:
            self.left = self.right = None
            self.e = (F(1), F(weights[0]))
            self.cdf = {}
            return
        m = self.n // 2
        self.left = Node(weights[:m], offset)
        self.right = Node(weights[m:], offset+m)
        e = [F(0)] * (self.n+1)
        for i,a in enumerate(self.left.e):
            for j,b in enumerate(self.right.e):
                e[i+j] += a*b
        self.e = tuple(e)
        self.cdf = {}
        for q in range(self.n+1):
            c = [F(0)]
            for j in range(self.left.n+1):
                k = q-j
                p = self.left.e[j]*self.right.e[k]/e[q] if 0 <= k <= self.right.n else F(0)
                c.append(c[-1]+p)
            assert c[-1] == 1
            self.cdf[q] = tuple(c)

    def masks(self,q):
        for c in combinations(range(self.offset,self.offset+self.n),q):
            yield sum(1 << i for i in c)

    def law(self,q):
        out = {}
        for mask in self.masks(q):
            p = F(1,self.e[q])
            for i,w in enumerate(self.weights,self.offset):
                if mask >> i & 1:
                    p *= w
            out[mask] = p
        assert sum(out.values()) == 1
        return out

    @lru_cache(None)
    def resize(self,mask,target):
        q = mask.bit_count()
        if q == target:
            return {mask:F(1)}
        if self.n == 1:
            return {(1 << self.offset) if target else 0:F(1)}
        left_mask = mask & (((1 << self.left.n)-1) << self.offset)
        right_mask = mask ^ left_mask
        j = left_mask.bit_count()
        old = self.cdf[q]
        new = self.cdf[target]
        low,high = old[j],old[j+1]
        assert high > low
        out = defaultdict(F)
        for jp in range(self.left.n+1):
            overlap = min(high,new[jp+1])-max(low,new[jp])
            if overlap <= 0:
                continue
            d = target-q
            assert min(0,d) <= jp-j <= max(0,d)
            p = overlap/(high-low)
            for ml,pl in self.left.resize(left_mask,jp).items():
                for mr,pr in self.right.resize(right_mask,target-jp).items():
                    out[ml|mr] += p*pl*pr
        assert sum(out.values()) == 1
        return dict(out)


def check(weights):
    t = Node(weights)
    cases = 0
    for q in range(t.n+1):
        source = t.law(q)
        for qp in range(t.n+1):
            got = defaultdict(F)
            for s,p in source.items():
                for sp,prob in t.resize(s,qp).items():
                    if qp >= q:
                        assert s & sp == s
                    else:
                        assert s & sp == sp
                    assert (s^sp).bit_count() == abs(qp-q)
                    got[sp] += p*prob
            assert dict(got) == t.law(qp)
            cases += 1
    return cases


def check_scale(weights,k,cut,scale):
    a,b = Node(weights[:cut]),Node(weights[cut:],cut)
    root = Node(weights)
    old = root.law(k)
    newweights = [w*scale if i<cut else w for i,w in enumerate(weights)]
    target = Node(newweights).law(k)
    pcount = defaultdict(F)
    qcount = defaultdict(F)
    amask = (1 << cut)-1
    for s,p in old.items():
        pcount[(s&amask).bit_count()] += p
    for s,p in target.items():
        qcount[(s&amask).bit_count()] += p
    residual = {j:max(F(0),qcount[j]-pcount[j]) for j in pcount}
    tv = sum(residual.values())
    got = defaultdict(F)
    p_equal = F(0)
    replacements = F(0)
    for s,p in old.items():
        sa = s & amask
        sb = s ^ sa
        j = sa.bit_count()
        stay = min(F(1),qcount[j]/pcount[j])
        kernel = {j:stay}
        if tv:
            for jp,r in residual.items():
                kernel[jp] = kernel.get(jp,F(0))+(1-stay)*r/tv
        for jp,c in kernel.items():
            if not c:
                continue
            assert (jp-j)*(scale-1) >= 0
            for spa,pa in a.resize(sa,jp).items():
                for spb,pb in b.resize(sb,k-jp).items():
                    sp = spa|spb
                    prob = p*c*pa*pb
                    got[sp] += prob
                    p_equal += prob*(sp == s)
                    replacements += prob*((sp^s).bit_count()//2)
    assert dict(got) == target
    assert p_equal == 1-tv
    mean_old = sum(j*p for j,p in pcount.items())
    mean_new = sum(j*p for j,p in qcount.items())
    assert replacements == abs(mean_new-mean_old)
    return len(old), p_equal, replacements


if __name__ == '__main__':
    total = 0
    for weights in ([1], [1,2], [1,3,2], [2,1,4,3], [1,7,2,5,3], [2,1,3,9,4,5], [1,2,3,4,5,6,7]):
        total += check(weights)
    scales = 0
    for weights in ([1,2,3,4], [2,7,1,3,5], [1,3,2,5,4,7]):
        for k in range(len(weights)+1):
            for cut in range(1,len(weights)):
                for scale in (F(1,3),F(1),F(2),F(7)):
                    check_scale(weights,k,cut,scale)
                    scales += 1
    print({'exact_resize_parameter_cases':total, 'exact_block_scale_cases':scales, 'status':'PASS'})
