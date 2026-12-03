"""Deterministic AVL Euler-event sequence for online deepest marked ancestors.

Stable event objects survive rotations. Every node stores subtree size,
weight sum and minimum over nonempty prefixes. No randomized priorities.
"""
from __future__ import annotations
from dataclasses import dataclass


@dataclass(eq=False, slots=True)
class Event:
    owner: int
    weight: int
    enter: bool
    left: Event | None = None
    right: Event | None = None
    parent: Event | None = None
    height: int = 1
    size: int = 1
    total: int = 0
    minimum: int = 0

    def __post_init__(self):
        self.total = self.minimum = self.weight


def size(n):
    return n.size if n is not None else 0


def height(n):
    return n.height if n is not None else 0


def total(n):
    return n.total if n is not None else 0


def pull(n):
    n.size = 1+size(n.left)+size(n.right)
    n.height = 1+max(height(n.left),height(n.right))
    center = total(n.left)+n.weight
    n.total = center+total(n.right)
    n.minimum = center
    if n.left is not None:
        n.left.parent = n
        n.minimum = min(n.minimum,n.left.minimum)
    if n.right is not None:
        n.right.parent = n
        n.minimum = min(n.minimum,center+n.right.minimum)


def rotate_left(n):
    r = n.right
    assert r is not None
    old_parent = n.parent
    n.right = r.left
    r.left = n
    pull(n); pull(r)
    r.parent = old_parent
    return r


def rotate_right(n):
    l = n.left
    assert l is not None
    old_parent = n.parent
    n.left = l.right
    l.right = n
    pull(n); pull(l)
    l.parent = old_parent
    return l


def balance(n):
    pull(n)
    if height(n.left)-height(n.right) > 1:
        if height(n.left.left) < height(n.left.right):
            n.left=rotate_left(n.left)
        return rotate_right(n)
    if height(n.right)-height(n.left) > 1:
        if height(n.right.right) < height(n.right.left):
            n.right=rotate_right(n.right)
        return rotate_left(n)
    return n


def insert(n, pos, e):
    if n is None:
        assert pos == 0
        return e
    l=size(n.left)
    if pos <= l:
        n.left=insert(n.left,pos,e)
    else:
        n.right=insert(n.right,pos-l-1,e)
    return balance(n)


def rank(e):
    """Zero-based event rank."""
    r=size(e.left)
    while e.parent is not None:
        p=e.parent
        if p.right is e:
            r+=1+size(p.left)
        else:
            assert p.left is e
        e=p
    return r


def select(n,i):
    while n is not None:
        l=size(n.left)
        if i == l:
            return n
        if i < l:
            n=n.left
        else:
            i-=l+1;n=n.right
    raise IndexError(i)


def prefix(n,count):
    """Sum of first count events."""
    s=0
    while n is not None and count:
        l=size(n.left)
        if count<=l:
            n=n.left
        else:
            s+=total(n.left)+n.weight
            count-=l+1;n=n.right
    return s


def last_below(n,count,base,threshold):
    """Last event among the first count events whose absolute prefix < threshold.

    Full included subtrees with minimum too large are discarded. At most
    O(log N) prefix decomposition pieces are inspected; only one matching
    complete piece is descended. A non-full piece lies on the boundary path.
    """
    if n is None or count <= 0:
        return None
    if count == n.size and base+n.minimum >= threshold:
        return None
    l=size(n.left)
    if count <= l:
        return last_below(n.left,count,base,threshold)
    center=base+total(n.left)+n.weight
    e=last_below(n.right,count-l-1,center,threshold)
    if e is not None:
        return e
    if center < threshold:
        return n
    return last_below(n.left,l,base,threshold)


class EulerMarks:
    def __init__(self):
        self.root=None
        self.enters=[Event(0,1,True)]
        self.exits=[Event(0,-1,False)]
        self._insert(0,self.enters[0]);self._insert(1,self.exits[0])

    def _insert(self,pos,event):
        self.root=insert(self.root,pos,event)
        self.root.parent=None

    def add_leaf(self,parent):
        v=len(self.enters)
        a,b=Event(v,0,True),Event(v,0,False)
        pos=rank(self.exits[parent])
        self._insert(pos,a);self._insert(pos+1,b)
        self.enters.append(a);self.exits.append(b)
        return v

    @staticmethod
    def _set(e,w):
        e.weight=w
        while e is not None:
            pull(e);e=e.parent

    def mark(self,v):
        assert self.enters[v].weight==0
        self._set(self.enters[v],1);self._set(self.exits[v],-1)

    def nearest(self,v):
        t=rank(self.enters[v])+1
        h=prefix(self.root,t)
        assert h>=1
        e=last_below(self.root,t-1,0,h)
        # If no nonempty prefix qualifies, prefix 0 qualifies.
        a=select(self.root,0 if e is None else rank(e)+1)
        assert a.enter and a.weight==1
        return a.owner

    def validate(self):
        def walk(n,parent):
            if n is None:return 0,0,0,None
            assert n.parent is parent
            ls,lh,lt,lm=walk(n.left,n)
            rs,rh,rt,rm=walk(n.right,n)
            c=lt+n.weight
            m=min([c]+([] if lm is None else [lm])+([] if rm is None else [c+rm]))
            assert (n.size,n.height,n.total,n.minimum)==(ls+rs+1,max(lh,rh)+1,c+rt,m)
            assert abs(lh-rh)<=1
            return n.size,n.height,n.total,n.minimum
        s,_,t,_=walk(self.root,None)
        assert s==2*len(self.enters) and t==0
        for a,b in zip(self.enters,self.exits):
            assert rank(a)<rank(b) and a.weight==-b.weight
