"""Generate a native scalar iPRA proof of an Euler-product exponent aggregation step.

The emitted certificate is independently checked by ProveIt's unmodified
raw_checker.py. Named syntax here is an untrusted convenience for constructing
well-scoped de Bruijn terms and proof packet templates.
"""
import json
from typing import NamedTuple

ZERO = ("z",)
SLOT = "hole"
STEP = "step"
INDEX = "index"
DUMMY = "dummy"
FREE = ["p", "a", "b", "s"]

def succ(term):
    return ("s", term)

def itr(index, seed, name, body):
    return ("i", index, seed, name, body)

def add(x, y):
    return itr(y, x, "add_result", succ("add_result"))

def times_p(x):
    return itr(x, ZERO, "multiple", add("multiple", "p"))

def power(index, seed):
    return itr(index, seed, STEP, times_p(STEP))

def raw(term, scope):
    if isinstance(term, str):
        return ["v", scope.index(term)]
    tag, *fields = term
    if tag == "i":
        index, seed, name, body = fields
        return ["i", raw(index, scope), raw(seed, scope), raw(body, [name] + scope)]
    return [tag, *(raw(field, scope) for field in fields)]

class Equation(NamedTuple):
    lhs: object
    rhs: object
    proof: object

def equality(left, right):
    return ("=", left, right)

def reflexive(u, scope):
    z_iter = itr(ZERO, u, "v", "v")
    return Equation(u, u, ["tr", raw(z_iter, scope), raw(u, scope),
                           raw(SLOT, [SLOT] + scope), None, None])

def symmetric(eq, scope):
    proof = ["tr", raw(eq.lhs, scope), raw(eq.rhs, scope),
             raw(eq.lhs, [SLOT] + scope), eq.proof, eq.proof]
    return Equation(eq.rhs, eq.lhs, proof)

def transitive(one, two, scope):
    assert one.rhs == two.lhs
    proof = ["tr", raw(two.lhs, scope), raw(two.rhs, scope),
             raw(SLOT, [SLOT] + scope), two.proof, symmetric(one, scope).proof]
    return Equation(one.lhs, two.rhs, proof)

def map_term(eq, template, scope):
    proof = ["tr", raw(eq.lhs, scope), raw(eq.rhs, scope),
             raw(template(SLOT), [SLOT] + scope), eq.proof,
             reflexive(template(eq.lhs), scope).proof]
    return Equation(template(eq.lhs), template(eq.rhs), proof)

def target(k):
    return equality(power(add("a", k), "s"), power(k, power("a", "s")))

def base_case(scope):
    simplify_index = Equation(add("a", ZERO), "a", None)
    left = map_term(simplify_index, lambda k: power(k, "s"), scope)
    right = Equation(power(ZERO, power("a", "s")), power("a", "s"), None)
    return transitive(left, symmetric(right, scope), scope)

def step_case(scope):
    k = INDEX
    _, left_at_k, right_at_k = target(k)
    simplify_index = Equation(add("a", succ(k)), succ(add("a", k)), None)
    first = map_term(simplify_index, lambda t: power(t, "s"), scope)
    unfold_left = Equation(first.rhs, times_p(left_at_k), None)
    use_induction = map_term(Equation(left_at_k, right_at_k, None), times_p, scope)
    unfold_right = Equation(target(succ(k))[2], times_p(right_at_k), None)
    middle = transitive(unfold_left, use_induction, scope)
    return transitive(first, transitive(middle, symmetric(unfold_right, scope), scope), scope)

def certificate():
    # DI at witness zero constructs the progress version of the closure.
    # DE opens it at a fresh variable. QE uses the base case at k=0.
    matrix = raw(target(INDEX), [INDEX, DUMMY] + FREE)
    introduction = ["di", raw(ZERO, FREE), step_case([INDEX] + FREE).proof]
    use = ["qe", matrix, raw("b", [DUMMY] + FREE), None,
           base_case([DUMMY] + FREE).proof]
    return {"variables": len(FREE), "context": [], "goal": raw(target("b"), FREE),
            "proof": ["de", matrix, introduction, use]}

if __name__ == "__main__":
    print(json.dumps(certificate(), separators=(",", ":")))
