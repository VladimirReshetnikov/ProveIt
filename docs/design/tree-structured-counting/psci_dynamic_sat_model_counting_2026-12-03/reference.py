"""Exact small-instance reference for PSCI.

The fixed expression shape is weighted and balanced. Values are immutable and
updates copy a single root-to-leaf path. Local CNF calls use exhaustive search;
matrix multiplication is classical. This tests reductions, not speed bounds.
Variable labels are positive integers; clauses are tuples of signed integers.
"""
from dataclasses import dataclass
from itertools import product
from bisect import bisect_left
from collections import Counter
from typing import Any


def canonical(clause):
    c = frozenset(clause)
    if 0 in c:
        raise ValueError('zero literal')
    if any(-l in c for l in c):
        return None
    return tuple(sorted(c))


def states(scope):
    return product((0, 1), repeat=len(scope))


def index(scope, alpha):
    i = 0
    for x in scope:
        i = (i << 1) | alpha[x]
    return i


def exclude(scope, values):
    return tuple(sorted(-x if y else x for x, y in zip(scope, values)))


def count_cnf(variables, clauses, fixed=None):
    """Count assignments on the full specified universe, including free vars."""
    fixed = dict(fixed or {})
    rest = tuple(x for x in variables if x not in fixed)
    # Simplify once to make exhaustive checks with gadgets faster.
    residual = []
    for c in clauses:
        if any(abs(l) in fixed and fixed[abs(l)] == int(l > 0) for l in c):
            continue
        r = tuple(l for l in c if abs(l) not in fixed)
        if not r:
            return 0
        residual.append(r)
    if not residual:
        return 1 << len(rest)
    total = 0
    for vals in states(rest):
        a = dict(zip(rest, vals))
        total += all(any(a[abs(l)] == int(l > 0) for l in c) for c in residual)
    return total


def weight_gadget(scope, table, fresh):
    """Return the clauses implementing exactly the given extension counts."""
    assert len(table) == 1 << len(scope)
    assert all(0 <= w <= 1 << len(fresh) for w in table)
    out = []
    for i, a in enumerate(states(scope)):
        for j, y in enumerate(states(fresh)):
            if j >= table[i]:
                out.append(exclude(scope + fresh, a + y))
    return frozenset(out)


def multiply(A, B, mode, mod):
    assert len(A[0]) == len(B)
    def entry(i,j):
        z = sum(A[i][k]*B[k][j] for k in range(len(B)))
        return int(z > 0) if mode == 'sat' else z % mod if mode == 'mod' else z
    return tuple(tuple(entry(i,j) for j in range(len(B[0]))) for i in range(len(A)))


@dataclass(frozen=True, eq=False)
class Shape:
    kind: str
    info: Any
    children: tuple = ()


@dataclass(frozen=True, eq=False)
class Node:
    shape: Shape
    value: Any
    children: tuple = ()


def weighted_product(items, weights, kind):
    """Ordered weighted median parenthesization, O(t log(t+1)) construction."""
    assert items and len(items) == len(weights) and min(weights)>0
    ps = [0]
    for w in weights:
        ps.append(ps[-1]+w)
    def go(lo, hi):
        if hi-lo == 1:
            return items[lo]
        # First pivot for which twice cumulative weight reaches total weight.
        target = (ps[lo]+ps[hi]+1)//2
        i = bisect_left(ps, target, lo+1, hi+1)-1
        pieces = []
        if i>lo: pieces.append(go(lo,i))
        pieces.append(items[i])
        if i+1<hi: pieces.append(go(i+1,hi))
        a=pieces[0]
        for b in pieces[1:]:
            a=Shape(kind, None, (a,b))
        return a
    return go(0,len(items))


class PSCI:
    def __init__(self,bags,parents,clauses,mode='sat',mod=3,k=3):
        assert mode in ('sat','mod','exact') and mod>=2 and k>=1
        self.mode,self.mod,self.k=mode,mod,k
        self.bags=tuple(tuple(sorted(set(b))) for b in bags)
        self.m=len(bags)
        assert self.m and len(parents)==len(clauses)==self.m and parents[0]==-1
        self.children=[[] for _ in bags]
        self.parents=tuple(parents)
        for v,p in enumerate(parents[1:],1):
            assert 0<=p<v, 'reference uses parent-before-child numbering'
            self.children[p].append(v)
        bagsets=list(map(set,self.bags))
        assert all(x>0 for b in bags for x in b)
        self.minus=[()]+[tuple(sorted(bagsets[v]&bagsets[p])) for v,p in enumerate(parents[1:],1)]
        occ=Counter(x for b in self.bags for x in b)
        links=Counter(x for s in self.minus for x in s)
        assert all(links[x]==c-1 for x,c in occ.items()), 'running intersection'
        self.variables=tuple(sorted(occ))
        self.size=[1]*self.m
        for v in range(self.m-1,0,-1): self.size[parents[v]]+=self.size[v]
        self.heavy=[max(cs,key=lambda c:(self.size[c],-c)) if cs else None for cs in self.children]
        self.plus=[self.minus[h] if h is not None else () for h in self.heavy]
        self.light=[tuple(c for c in cs if c!=self.heavy[v]) for v,cs in enumerate(self.children)]
        self.ports=[tuple(sorted(set(self.minus[v]).union(*(self.minus[c] for c in self.children[v])))) for v in range(self.m)]
        self.scopes=[tuple(sorted({self.minus[c] for c in self.light[v]}-{()})) for v in range(self.m)]
        self.local_shapes={}
        self.shape=self._path(0)
        self.parent_shape={}
        stack=[self.shape]
        self.depth=0; self.shape_count=0
        while stack:
            s=stack.pop();self.shape_count+=1
            for i,c in enumerate(s.children):
                assert c not in self.parent_shape
                self.parent_shape[c]=(s,i);stack.append(c)
        self.depth=max(len(self.route(v)) for v in range(self.m))
        init=[self._clauses(v,c) for v,c in enumerate(clauses)]
        self.root=self._initial(self.shape,init)
        self.last_copies=0

    def _clauses(self,v,clauses):
        result=set()
        for c in clauses:
            c=canonical(c)
            if c is None: continue
            assert len(c)<=self.k and all(abs(l) in self.bags[v] for l in c)
            result.add(c)
        return frozenset(result)

    def _path(self,head):
        mats=[]; weights=[];v=head
        while v is not None:
            loc=Shape('local',v);self.local_shapes[v]=loc
            ls=self.light[v]
            if ls:
                lifts=[Shape('lift',(v,c),(self._path(c),)) for c in ls]
                agg=weighted_product(lifts,[self.size[c] for c in ls],'aggregate')
            else: agg=Shape('identity',v)
            mats.append(Shape('bag',v,(loc,agg)))
            weights.append(1+sum(self.size[c] for c in ls));v=self.heavy[v]
        return weighted_product(mats,weights,'matmul')

    def route(self,v):
        s=self.local_shapes[v];path=[]
        while s in self.parent_shape:
            s,i=self.parent_shape[s];path.append(i)
        return tuple(reversed(path))

    def _local_value(self,v,clauses):
        if self.mode!='exact': return clauses
        port=self.ports[v]
        f=tuple(count_cnf(self.bags[v],clauses,dict(zip(port,a))) for a in states(port))
        return (clauses,f)

    def _identity(self,v):
        if self.mode=='sat': return frozenset()
        if self.mode=='exact': return (1,)*(1<<len(self.ports[v]))
        # Scope order: empty then the distinct nonempty scopes.
        return tuple((1,)*(1<<len(s)) for s in ((),)+self.scopes[v])

    def _lift(self,v,c,M):
        scope=self.minus[c]; vec=tuple(row[0] for row in M)
        assert all(len(row)==1 for row in M)
        if self.mode=='sat':
            return frozenset(exclude(scope,a) for a,z in zip(states(scope),vec) if not z)
        if self.mode=='exact':
            port=self.ports[v]
            return tuple(vec[index(scope,dict(zip(port,a)))] for a in states(port))
        arr=list(self._identity(v));arr[(((),)+self.scopes[v]).index(scope)]=vec
        return tuple(arr)

    def _agg(self,a,b):
        if self.mode=='sat': return a|b
        if self.mode=='exact': return tuple(x*y for x,y in zip(a,b))
        return tuple(tuple(x*y%self.mod for x,y in zip(row1,row2)) for row1,row2 in zip(a,b))

    def _bag(self,v,loc,g):
        left,right=self.minus[v],self.plus[v]
        if self.mode=='exact':
            out=[[0]*(1<<len(right)) for _ in states(left)]
            for vals,f,z in zip(states(self.ports[v]),loc[1],g):
                a=dict(zip(self.ports[v],vals));out[index(left,a)][index(right,a)]+=f*z
            return tuple(map(tuple,out))
        variables=self.bags[v];cs=loc;scale=1
        if self.mode=='sat': cs=loc|g
        else:
            ell=(self.mod-1).bit_length();scale=g[0][0];new=[];extra=[]
            # Fresh names local to this call; no cross-bag variables.
            base=max(variables,default=0)+1
            for t,(scope,table) in enumerate(zip(self.scopes[v],g[1:])):
                fresh=tuple(range(base+t*ell,base+(t+1)*ell));extra.extend(fresh)
                new.extend(weight_gadget(scope,table,fresh))
            cs=loc|frozenset(new);variables=variables+tuple(extra)
        out=[]
        for a in states(left):
            p=dict(zip(left,a));row=[]
            for b in states(right):
                h=dict(zip(right,b))
                if any(p[x]!=h[x] for x in p.keys()&h.keys()): z=0
                else: z=count_cnf(variables,cs,p|h)
                row.append(int(z>0) if self.mode=='sat' else z*scale%self.mod)
            out.append(tuple(row))
        return tuple(out)

    def _eval(self,s,children):
        vals=[c.value for c in children]
        if s.kind=='identity': return self._identity(s.info)
        if s.kind=='lift': return self._lift(*s.info,vals[0])
        if s.kind=='aggregate': return self._agg(*vals)
        if s.kind=='bag': return self._bag(s.info,*vals)
        if s.kind=='matmul': return multiply(*vals,self.mode,self.mod)
        raise ValueError(s.kind)

    def _initial(self,s,clauses):
        if s.kind=='local': return Node(s,self._local_value(s.info,clauses[s.info]))
        children=tuple(self._initial(c,clauses) for c in s.children)
        return Node(s,self._eval(s,children),children)

    def query(self,root=None):
        root=self.root if root is None else root
        assert root.shape is self.shape and len(root.value)==len(root.value[0])==1
        return root.value[0][0]

    def edit(self,root,v,clause,present):
        assert root.shape is self.shape
        c=canonical(clause)
        if c is None:
            self.last_copies=0;return root
        assert len(c)<=self.k and all(abs(l) in self.bags[v] for l in c)
        path=self.route(v);node=root;anc=[]
        for i in path:
            anc.append((node,i));node=node.children[i]
        assert node.shape is self.local_shapes[v]
        clauses=node.value[0] if self.mode=='exact' else node.value
        new=clauses|{c} if present else clauses-{c}
        if clauses==new:
            self.last_copies=0;return root
        node=Node(node.shape,self._local_value(v,new));self.last_copies=1
        for old,i in reversed(anc):
            ch=list(old.children);ch[i]=node;ch=tuple(ch)
            node=Node(old.shape,self._eval(old.shape,ch),ch);self.last_copies+=1
        assert self.last_copies==len(path)+1
        return node
