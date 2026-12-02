"""Reference implementation of the signed CNF-test circuit compiler.

Positive integer literals represent a bit; negative literals represent NOT.
Gate j (0-based) has output number n+j+1. A gate is (clauses, inverted).
An output is a signed literal or a Python bool. No fast AF-E01 implementation
is included: slow_count is an independent small-instance DPLL oracle.
"""
from functools import lru_cache
from itertools import product, combinations


def normalize(clauses, bound):
    result = set()
    for clause in clauses:
        c = set(clause)
        if any(type(lit) is not int or lit == 0 or abs(lit) > bound for lit in c):
            raise ValueError('invalid literal')
        if any(-lit in c for lit in c):
            continue
        result.add(tuple(sorted(c)))
    return tuple(sorted(result))


def value(lit, bits):
    if type(lit) is bool:
        return lit
    return bool(bits[abs(lit)-1]) == (lit > 0)


def evaluate(n, gates, out, inputs):
    if len(inputs) != n:
        raise ValueError('bad input length')
    bits = list(inputs)
    for j, (clauses, inv) in enumerate(gates):
        h = all(any(value(lit, bits) for lit in clause)
                for clause in normalize(clauses, n+j))
        bits.append(bool(h) ^ bool(inv))
    return value(out, bits), bits


def relation(variables, predicate):
    """CNF forbidding precisely the inconsistent truth-table rows."""
    return [tuple(-v if a else v for v, a in zip(variables, row))
            for row in product((0, 1), repeat=len(variables)) if not predicate(*row)]


def compile_counts(n, gates, out, k=2, conditions=(), pad_to=4):
    """Return (variable count, even CNF, odd CNF, long-clause count)."""
    if k < 2 or n < 0:
        raise ValueError('invalid n or width')
    g = len(gates)
    base = n+g
    nv = base
    clauses = []
    signs = []
    long_count = 0

    def new():
        nonlocal nv
        nv += 1
        return nv

    for j, (raw, inverted) in enumerate(gates):
        z = n+j+1
        u = -z if inverted else z
        b, t = new(), new()
        signs.append(t)
        clauses.extend([(b, -u), (-t, b), (-t, -u), (t, -b, u)])
        for D in normalize(raw, z-1):
            if len(D) <= k:
                clauses.append((-b,)+D)
            else:
                a = new()
                long_count += 1
                signs.append(a)
                clauses.append((-a, b))
                clauses.extend((-a, -lit) for lit in D)

    if type(out) is bool:
        if not out:
            clauses.append(())
    else:
        if out == 0 or abs(out) > base:
            raise ValueError('invalid output')
        clauses.append((out,))
    for literal in conditions:
        if type(literal) is not int or literal == 0 or abs(literal) > base:
            raise ValueError('invalid condition')
        clauses.append((literal,))

    p = None
    for s in signs:
        new_p = new()
        if p is None:
            clauses.extend(relation((s, new_p), lambda x,y: x == y))
        else:
            clauses.extend(relation((p, s, new_p), lambda x,y,z: (x ^ y) == z))
        p = new_p
    assert nv == n+4*g+2*long_count
    while nv < max(4, pad_to):
        clauses.append((new(),))

    def canon(cnf):
        # Keep tautologies, because AF-E01 requires every declared variable
        # to occur, and allows tautological clauses.
        return tuple(sorted(set(tuple(sorted(set(c))) for c in cnf)))

    clauses.extend((v, -v) for v in range(1,nv+1))
    even = canon(clauses + ([( -p,)] if p is not None else []))
    odd = canon(clauses + ([(p,)] if p is not None else [()]))
    assert max(map(len, even+odd), default=0) <= k+1
    return nv, even, odd, long_count


def slow_count(n, clauses):
    """An exact reference #SAT backend, not the claimed subexponential one."""
    cnf = normalize(clauses, n)

    def restrict(cs, lit):
        return tuple(sorted(set(tuple(x for x in c if x != -lit)
                                for c in cs if lit not in c)))

    @lru_cache(maxsize=None)
    def rec(cs, free):
        if () in cs:
            return 0
        if not cs:
            return 1 << free
        # Each eliminated variable occurs in the current CNF.
        units = [c[0] for c in cs if len(c) == 1]
        if units:
            return rec(restrict(cs, units[0]), free-1)
        counts = {}
        for c in cs:
            for x in c:
                counts[abs(x)] = counts.get(abs(x), 0)+1
        v = max(counts, key=counts.get)
        return rec(restrict(cs, v), free-1)+rec(restrict(cs, -v), free-1)
    return rec(cnf, n)


def signed_count(n, gates, out, k=2, conditions=(), oracle=slow_count):
    V, f0, f1, _ = compile_counts(n,gates,out,k,conditions)
    return oracle(V,f0)-oracle(V,f1)


def dimacs(n, clauses):
    return 'p cnf %d %d\n' % (n,len(clauses)) + ''.join(
        ' '.join(map(str,c))+(' ' if c else '')+'0\n' for c in clauses)


def at_most_gate(literals, t):
    """CNF gate for at most t true literals (distinct variable names)."""
    if t < 0:
        return (((),), False)
    return (tuple(tuple(-x for x in S) for S in combinations(literals,t+1)), False)


def at_least_gate(literals, t):
    cs, _ = at_most_gate(literals, t-1)
    return cs, True
