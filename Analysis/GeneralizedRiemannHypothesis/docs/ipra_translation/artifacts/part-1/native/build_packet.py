"""Generate raw proofs for integer bounds in the dyadic prime-packet argument.

Each scalar variable is arbitrary. Only the independent upstream checker
decides whether a generated tree proves its submitted sequent.
"""
from dataclasses import dataclass
from functools import cached_property
from pathlib import Path
import json

ZERO = ('z',)
HOLE = '$hole'


def succ(x):
    return ('s', x)


def add(a, b):
    return ('i', b, a, '$sum', succ('$sum'))


def mul(a, b):
    return ('i', b, ZERO, '$product', add('$product', a))


def raw(t, scope):
    if isinstance(t, str):
        return ['v', scope.index(t)]
    tag, *xs = t
    if tag == 'i':
        n, base, var, body = xs
        return ['i', raw(n, scope), raw(base, scope), raw(body, [var] + scope)]
    return [tag, *(raw(x, scope) for x in xs)]


@dataclass
class Link:
    left: object
    right: object
    forward: object
    backward: object

    @cached_property
    def pos(self):
        return self.forward()

    @cached_property
    def neg(self):
        return self.backward()

    def flip(self):
        return Link(self.right, self.left, lambda: self.neg, lambda: self.pos)


def trans(s, t, template, p, q, sc):
    return ['tr', raw(s, sc), raw(t, sc), raw(template, [HOLE] + sc), p, q]


def leaf(a, b, sc, p=None):
    return Link(a, b, lambda: p, lambda: trans(a, b, a, p, p, sc))


def identity(x, sc):
    zero_loop = ('i', ZERO, x, '$id', '$id')
    return trans(zero_loop, x, HOLE, None, None, sc)


def cong(e, fn, sc):
    a, b = e.left, e.right
    right = fn(b)
    left = fn(a)
    return Link(left, right,
                lambda: trans(a, b, fn(HOLE), e.pos, identity(left, sc), sc),
                lambda: trans(b, a, fn(HOLE), e.neg, identity(right, sc), sc))


def chain(sc, *parts):
    first = parts[0]
    for second in parts[1:]:
        assert first.right == second.left, (first.right, second.left)
        a, b, c = first.left, first.right, second.right
        first = Link(a, c,
            lambda x=first, y=second: trans(y.left, y.right, HOLE, y.pos, x.neg, sc),
            lambda x=first, y=second: trans(x.right, x.left, HOLE, x.neg, y.pos, sc))
    return first


def induction(matrix, at, sc, start, next_step):
    # Matrix terms do not refer to the fresh existential witness.
    v = '$index' + str(len(sc))
    w = '$dummy' + str(len(sc))
    a, b = matrix(v)
    mat = raw(('=', a, b), [v, w] + sc)
    inner = [v] + sc
    base_scope = [w] + sc
    proof = ['de', mat,
             ['di', raw(ZERO, sc), next_step(v, inner).pos],
             ['qe', mat, raw(at, base_scope), None, start(base_scope).pos]]
    return leaf(*matrix(at), sc, p=proof)


def zero_left(a, sc):
    def step(k, s):
        return chain(s, leaf(add(ZERO, succ(k)), succ(add(ZERO, k)), s),
                     cong(leaf(add(ZERO, k), k, s), succ, s))
    return induction(lambda k: (add(ZERO, k), k), a, sc,
                     lambda s: leaf(add(ZERO, ZERO), ZERO, s), step)


def succ_left(a, b, sc):
    def start(s):
        return chain(s, leaf(add(succ(a), ZERO), succ(a), s),
                     cong(leaf(add(a, ZERO), a, s).flip(), succ, s))
    def step(k, s):
        ih = leaf(add(succ(a), k), succ(add(a, k)), s)
        unfold = leaf(add(succ(a), succ(k)), succ(ih.left), s)
        fold = cong(leaf(add(a, succ(k)), succ(add(a, k)), s).flip(), succ, s)
        return chain(s, unfold, cong(ih, succ, s), fold)
    return induction(lambda k: (add(succ(a), k), succ(add(a, k))), b, sc, start, step)


def assoc(a, b, c, sc):
    def matrix(k):
        return add(add(a, b), k), add(a, add(b, k))
    def start(s):
        return chain(s, leaf(matrix(ZERO)[0], add(a, b), s),
                     cong(leaf(add(b, ZERO), b, s).flip(), lambda z: add(a, z), s))
    def step(k, s):
        left, right = matrix(k)
        left1, right1 = matrix(succ(k))
        return chain(s, leaf(left1, succ(left), s),
                     cong(leaf(left, right, s), succ, s),
                     leaf(add(a,succ(add(b,k))), succ(right), s).flip(),
                     cong(leaf(add(b,succ(k)),succ(add(b,k)),s).flip(),
                          lambda z: add(a,z),s))
    return induction(matrix, c, sc, start, step)


def comm(a, b, sc):
    def start(s):
        return chain(s, leaf(add(a,ZERO), a, s), zero_left(a,s).flip())
    def step(k, s):
        return chain(s, leaf(add(a,succ(k)), succ(add(a,k)), s),
                     cong(leaf(add(a,k),add(k,a),s),succ,s),
                     succ_left(k,a,s).flip())
    return induction(lambda k:(add(a,k),add(k,a)),b,sc,start,step)


def swap(a,b,c,sc):
    """(a+b)+c = (a+c)+b."""
    return chain(sc, assoc(a,b,c,sc), cong(comm(b,c,sc),lambda z:add(a,z),sc),
                 assoc(a,c,b,sc).flip())


def interchange(a,b,c,d,sc):
    """(a+b)+(c+d) = (a+c)+(b+d)."""
    return chain(sc,assoc(add(a,b),c,d,sc).flip(),
                 cong(swap(a,b,c,sc),lambda z:add(z,d),sc), assoc(add(a,c),b,d,sc))


def packet(scope, context, goal):
    return {'variables':len(scope),'context':[raw(('=',a,b),scope) for a,b in context],
            'goal':raw(('=', goal.left, goal.right),scope),'proof':goal.pos}


def cancel():
    # From b_hi+s = D+D+e and D+t = b_lo+f recover an explicit
    # upper-bound witness after cancelling a common dyadic main term.
    sc = ['high','low','center','e','f','s','t']
    high, low, center, e, f, s, t = sc
    twice = lambda x: add(x,x)
    h1 = leaf(add(high,s),add(twice(center),e),sc)
    h2 = leaf(add(center,t),add(low,f),sc)
    result = chain(sc, assoc(high,s,twice(t),sc).flip(),
                   cong(h1,lambda x:add(x,twice(t)),sc),
                   swap(twice(center),e,twice(t),sc),
                   cong(interchange(center,center,t,t,sc),lambda x:add(x,e),sc),
                   cong(h2,lambda x:add(twice(x),e),sc),
                   cong(interchange(low,f,low,f,sc),lambda x:add(x,e),sc),
                   assoc(twice(low),twice(f),e,sc))
    return packet(sc,[(h1.left,h1.right),(h2.left,h2.right)],result)


def cancel_reverse():
    # D+D+s=high+e and low+t=D+f imply 2*low+(2*t+s)=high+(2*f+e).
    sc = ['high','low','center','e','f','s','t']
    high, low, center, e, f, s, t = sc
    twice = lambda x:add(x,x)
    h1 = leaf(add(twice(center),s),add(high,e),sc)
    h2 = leaf(add(low,t),add(center,f),sc)
    result = chain(sc,assoc(twice(low),twice(t),s,sc).flip(),
                   cong(interchange(low,low,t,t,sc),lambda x:add(x,s),sc),
                   cong(h2,lambda x:add(twice(x),s),sc),
                   cong(interchange(center,f,center,f,sc),lambda x:add(x,s),sc),
                   swap(twice(center),twice(f),s,sc),
                   cong(h1,lambda x:add(x,twice(f)),sc),
                   assoc(high,e,twice(f),sc),
                   cong(comm(e,twice(f),sc),lambda x:add(high,x),sc))
    return packet(sc,[(h1.left,h1.right),(h2.left,h2.right)],result)


def right_add(a,b,c,sc):
    def matrix(k):
        return mul(a,add(b,k)), add(mul(a,b),mul(a,k))
    def start(s):
        return chain(s,cong(leaf(add(b,ZERO),b,s),lambda z:mul(a,z),s),
                     leaf(add(mul(a,b),ZERO),mul(a,b),s).flip(),
                     cong(leaf(mul(a,ZERO),ZERO,s).flip(),lambda z:add(mul(a,b),z),s))
    def step(k,s):
        old, short = matrix(k)
        return chain(s,cong(leaf(add(b,succ(k)),succ(add(b,k)),s),lambda z:mul(a,z),s),
                     leaf(mul(a,succ(add(b,k))),add(old,a),s),
                     cong(leaf(old,short,s),lambda z:add(z,a),s),
                     assoc(mul(a,b),mul(a,k),a,s),
                     cong(leaf(mul(a,succ(k)),add(mul(a,k),a),s).flip(),
                          lambda z:add(mul(a,b),z),s))
    return induction(matrix,c,sc,start,step)


def left_add(a,b,c,sc):
    def matrix(k):
        return mul(add(a,b),k),add(mul(a,k),mul(b,k))
    def start(s):
        return chain(s,leaf(matrix(ZERO)[0],ZERO,s),
                     leaf(add(ZERO,ZERO),ZERO,s).flip(),
                     cong(leaf(mul(a,ZERO),ZERO,s).flip(),lambda z:add(z,ZERO),s),
                     cong(leaf(mul(b,ZERO),ZERO,s).flip(),lambda z:add(mul(a,ZERO),z),s))
    def step(k,s):
        old, short = matrix(k)
        return chain(s,leaf(matrix(succ(k))[0],add(old,add(a,b)),s),
                     cong(leaf(old,short,s),lambda z:add(z,add(a,b)),s),
                     interchange(mul(a,k),mul(b,k),a,b,s),
                     cong(leaf(mul(a,succ(k)),add(mul(a,k),a),s).flip(),
                          lambda z:add(z,add(mul(b,k),b)),s),
                     cong(leaf(mul(b,succ(k)),add(mul(b,k),b),s).flip(),
                          lambda z:add(mul(a,succ(k)),z),s))
    return induction(matrix,c,sc,start,step)


def mul_assoc(a,b,c,sc):
    def matrix(k):
        return mul(mul(a,b),k),mul(a,mul(b,k))
    def start(s):
        return chain(s,leaf(matrix(ZERO)[0],ZERO,s),leaf(mul(a,ZERO),ZERO,s).flip(),
                     cong(leaf(mul(b,ZERO),ZERO,s).flip(),lambda z:mul(a,z),s))
    def step(k,s):
        left, right = matrix(k)
        return chain(s,leaf(matrix(succ(k))[0],add(left,mul(a,b)),s),
                     cong(leaf(left,right,s),lambda z:add(z,mul(a,b)),s),
                     right_add(a,mul(b,k),b,s).flip(),
                     cong(leaf(mul(b,succ(k)),add(mul(b,k),b),s).flip(),
                          lambda z:mul(a,z),s))
    return induction(matrix,c,sc,start,step)


def zero_times(a,sc):
    def step(k,s):
        return chain(s,leaf(mul(ZERO,succ(k)),add(mul(ZERO,k),ZERO),s),
                     leaf(add(mul(ZERO,k),ZERO),mul(ZERO,k),s),
                     leaf(mul(ZERO,k),ZERO,s))
    return induction(lambda k:(mul(ZERO,k),ZERO),a,sc,lambda s:leaf(mul(ZERO,ZERO),ZERO,s),step)


def mul_succ_left(a,b,sc):
    def matrix(k):
        return mul(succ(a),k),add(mul(a,k),k)
    def start(s):
        return chain(s,leaf(matrix(ZERO)[0],ZERO,s),leaf(mul(a,ZERO),ZERO,s).flip(),
                     leaf(add(mul(a,ZERO),ZERO),mul(a,ZERO),s).flip())
    def step(k,s):
        left, right = matrix(k)
        return chain(s,leaf(matrix(succ(k))[0],add(left,succ(a)),s),
                     cong(leaf(left,right,s),lambda z:add(z,succ(a)),s),
                     leaf(add(right,succ(a)),succ(add(right,a)),s),
                     cong(swap(mul(a,k),k,a,s),succ,s),
                     leaf(add(add(mul(a,k),a),succ(k)),succ(add(add(mul(a,k),a),k)),s).flip(),
                     cong(leaf(mul(a,succ(k)),add(mul(a,k),a),s).flip(),
                          lambda z:add(z,succ(k)),s))
    return induction(matrix,b,sc,start,step)


def mul_comm(a,b,sc):
    def start(s):
        return chain(s,leaf(mul(a,ZERO),ZERO,s),zero_times(a,s).flip())
    def step(k,s):
        return chain(s,leaf(mul(a,succ(k)),add(mul(a,k),a),s),
                     cong(leaf(mul(a,k),mul(k,a),s),lambda z:add(z,a),s),
                     mul_succ_left(k,a,s).flip())
    return induction(lambda k:(mul(a,k),mul(k,a)),b,sc,start,step)


def square_product(h,A,sc):
    return chain(sc,mul_assoc(h,A,mul(h,A),sc),
                 cong(mul_assoc(A,h,A,sc).flip(),lambda z:mul(h,z),sc),
                 cong(mul_comm(A,h,sc),lambda z:mul(h,mul(z,A)),sc),
                 cong(mul_assoc(h,A,A,sc),lambda z:mul(h,z),sc),
                 mul_assoc(h,h,mul(A,A),sc).flip())


def square_slack():
    sc = ['d','u','h','A','v','n']
    d,u,h,A,v,n = sc
    sq = lambda x:mul(x,x)
    E = leaf(add(d,u),mul(h,A),sc)
    N = leaf(add(sq(h),v),n,sc)
    # (d+u)^2=d*d + (d*u + u*(d+u)).
    expand = chain(sc,left_add(d,u,add(d,u),sc),
                   cong(right_add(d,d,u,sc),lambda z:add(z,mul(u,add(d,u))),sc),
                   assoc(sq(d),mul(d,u),mul(u,add(d,u)),sc))
    extra = mul(v,sq(A))
    slack = add(mul(d,u),mul(u,add(d,u)))
    result = chain(sc,assoc(sq(d),slack,extra,sc).flip(),
                   cong(expand.flip(),lambda z:add(z,extra),sc),
                   cong(E,lambda z:add(sq(z),extra),sc),
                   cong(square_product(h,A,sc),lambda z:add(z,extra),sc),
                   left_add(sq(h),v,sq(A),sc).flip(),
                   cong(N,lambda z:mul(z,sq(A)),sc))
    return packet(sc,[(E.left,E.right),(N.left,N.right)],result)


if __name__ == '__main__':
    for name, make in [('dyadic_upper',cancel),('dyadic_lower',cancel_reverse),
                       ('square_budget',square_slack)]:
        data = json.dumps(make(),separators=(',',':'))+'\n'
        Path(__file__).with_name(name+'.json').write_text(data)
