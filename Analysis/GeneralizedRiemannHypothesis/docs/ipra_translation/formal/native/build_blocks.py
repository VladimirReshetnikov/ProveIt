"""Generate a five-variable scalar iPRA proof of grouping into equal affine blocks.

The named syntax and transport encodings follow the generator in the input
archive. The nested inductions and block-compression goal are new.
"""
from dataclasses import dataclass
import json
from pathlib import Path

ZERO = ('z',)
HOLE = '$subst'


def succ(t):
    return ('s', t)


def iterate(n, seed, variable, body):
    return ('i', n, seed, variable, body)


def add(x, y):
    return iterate(y, x, '$plus', succ('$plus'))


def mul(a, b):
    return iterate(b, ZERO, '$prod', add('$prod', a))


def affine(x):
    return add(mul('p', x), 'c')


def run(n, seed):
    return iterate(n, seed, '$affine', affine('$affine'))


def blocks(a, b, seed):
    return iterate(b, seed, '$block', run(a, '$block'))


def raw(t, scope):
    if isinstance(t, str):
        return ['v', scope.index(t)]
    tag, *args = t
    if tag == 'i':
        n, seed, variable, body = args
        return [tag, raw(n, scope), raw(seed, scope), raw(body, [variable] + scope)]
    return [tag, *(raw(x, scope) for x in args)]


@dataclass(frozen=True)
class Eq:
    lhs: object
    rhs: object
    proof: object = None

    def formula(self):
        return ('=', self.lhs, self.rhs)


def refl(x, scope):
    identity = iterate(ZERO, x, '$identity', '$identity')
    return Eq(x, x, ['tr', raw(identity, scope), raw(x, scope),
                      raw(HOLE, [HOLE] + scope), None, None])


def reverse(eq, scope):
    return Eq(eq.rhs, eq.lhs,
              ['tr', raw(eq.lhs, scope), raw(eq.rhs, scope),
               raw(eq.lhs, [HOLE] + scope), eq.proof, eq.proof])


def lift(eq, f, scope):
    return Eq(f(eq.lhs), f(eq.rhs),
              ['tr', raw(eq.lhs, scope), raw(eq.rhs, scope),
               raw(f(HOLE), [HOLE] + scope), eq.proof,
               refl(f(eq.lhs), scope).proof])


def chain(scope, first, *following):
    for nxt in following:
        assert first.rhs == nxt.lhs
        first = Eq(first.lhs, nxt.rhs,
                   ['tr', raw(nxt.lhs, scope), raw(nxt.rhs, scope),
                    raw(HOLE, [HOLE] + scope), nxt.proof, reverse(first, scope).proof])
    return first


def induction(goal, at, name, scope, base, step):
    i = name + '_index'
    dummy = name + '_dummy'
    matrix = raw(goal(i).formula(), [i, dummy] + scope)
    intro = ['di', raw(ZERO, scope), step(i, [i] + scope).proof]
    use = ['qe', matrix, raw(at, [dummy] + scope), None, base([dummy] + scope).proof]
    return Eq(goal(at).lhs, goal(at).rhs, ['de', matrix, intro, use])


def split(u, v, seed, scope):
    """Derive run(u+v,s) = run(v,run(u,s)) at symbolic terms u,v,s."""
    def goal(k):
        return Eq(run(add(u, k), seed), run(k, run(u, seed)))

    def base(sc):
        first = lift(Eq(add(u, ZERO), u), lambda z: run(z, seed), sc)
        return chain(sc, first, reverse(Eq(goal(ZERO).rhs, run(u, seed)), sc))

    def step(k, sc):
        ih = goal(k)
        first = lift(Eq(add(u, succ(k)), succ(add(u, k))), lambda z: run(z, seed), sc)
        return chain(sc, first, Eq(first.rhs, affine(ih.lhs)),
                     lift(ih, affine, sc), reverse(Eq(goal(succ(k)).rhs, affine(ih.rhs)), sc))

    return induction(goal, v, '$inner', scope, base, step)


def certificate():
    scope = ['p', 'c', 'a', 'b', 'seed']
    a, seed = 'a', 'seed'

    def goal(k):
        return Eq(run(mul(a, k), seed), blocks(a, k, seed))

    def base(sc):
        first = lift(Eq(mul(a, ZERO), ZERO), lambda n: run(n, seed), sc)
        return chain(sc, first, Eq(run(ZERO, seed), seed),
                     reverse(Eq(blocks(a, ZERO, seed), seed), sc))

    def step(k, sc):
        ih = goal(k)
        first = lift(Eq(mul(a, succ(k)), add(mul(a, k), a)), lambda n: run(n, seed), sc)
        inner = split(mul(a, k), a, seed, sc)
        third = lift(ih, lambda x: run(a, x), sc)
        fourth = reverse(Eq(blocks(a, succ(k), seed), third.rhs), sc)
        return chain(sc, first, inner, third, fourth)

    result = induction(goal, 'b', '$outer', scope, base, step)
    return {'variables': len(scope), 'context': [], 'goal': raw(result.formula(), scope),
            'proof': result.proof}


if __name__ == '__main__':
    path = Path(__file__).with_name('affine_blocks.json')
    path.write_text(json.dumps(certificate(), separators=(',', ':')) + '\n')
