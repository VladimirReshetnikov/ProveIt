"""Execute the two orientations on ramified characteristic-two test rings.

A bit polynomial encodes an element of F_2[u]/u^PREC, with pi=u^GRID.
The chosen ramification grid contains the needed roots modulo pi. After each
step check every prior ordered pairing and compute each determinant directly.
Python 3 standard library.
"""
from itertools import permutations, product
from random import Random

GRID, PREC = 64, 64 * 24
MASK = (1 << PREC) - 1
MOD_PI = (1 << GRID) - 1


def multiply(a, b):
    if a.bit_count() < b.bit_count():
        a, b = b, a
    total = 0
    while b:
        low = b & -b
        total ^= a << (low.bit_length() - 1)
        b ^= low
    return total & MASK


def sum_mod2(items):
    result = 0
    for value in items:
        result ^= value
    return result


def power_frobenius(x, q):
    out = 0
    while x:
        low = x & -x
        degree = (low.bit_length() - 1) * q
        if degree < PREC:
            out |= 1 << degree
        x ^= low
    return out


def root_mod_pi(x, q):
    x &= MOD_PI
    out = 0
    while x:
        low = x & -x
        degree = low.bit_length() - 1
        assert degree % q == 0, "test grid lacks this root"
        out |= 1 << (degree // q)
        x ^= low
    return out


def dot(x, y):
    return sum_mod2(multiply(a, b) for a, b in zip(x, y))


def determinant(matrix):
    n = len(matrix)
    terms = []
    for permutation in permutations(range(n)):
        term = 1
        for i, j in enumerate(permutation):
            term = multiply(term, matrix[i][j])
        terms.append(term)
    return sum_mod2(terms)  # signs coincide in characteristic two


def order(x):
    return (x & -x).bit_length() - 1 if x else PREC


def weights(counts, marked, q):
    left, right = counts
    lm, rm = marked
    # Counts include h=0, just as in the Lean range; N=len(left).
    r, k = sum(left)-left[1], sum(right)-right[1]
    B = sum(h*c for h, c in enumerate(left) if h != 1)
    Bp = sum(h*c for h, c in enumerate(right) if h != 1)
    a = 0 if lm else left[1]
    c = 0 if rm else right[1]
    plans = (B+a, B+q*(k+c), q*(Bp+right[1]), q*Bp+r+(0 if rm else a))
    old = min(a, q*(k+c)) + r + min(B, q*Bp)
    assert min(plans) <= old
    return plans, old


def example(seed, tie_offset):
    rng = Random(seed)
    marks = [bool(seed & 1), bool(seed & 2)]
    # h=3 has zero budget and is outside the charged height range.
    counts = [[rng.randrange(5) for _ in range(3)] for _ in marks]
    heights = range(4)
    blocks = {}
    originals = {}
    for place, h in product(range(2), heights):
        # In the statement all heights share initial y. Generate it below.
        blocks[place, h] = [[int(i == j) for j in range(h)] for i in range(h)]
    for place in range(2):
        originals[place] = [[rng.choice([1, 0, 1 << GRID, (1 << (GRID//2)) | 1])
                            for _ in range(3)] for _ in range(3)]

    def directions(place, h):
        base = originals[place][:h]
        return [[dot(row, [b[a] for b in base]) for a in range(3)]
                for row in blocks[place, h]]

    def scale(place, h, step):
        g = blocks[place, h]
        blocks[place, h] = [[(x << step) & MASK for x in row] for row in g]

    def kill(place, h, form, step):
        g = blocks[place, h]
        vals = [dot(row, form) for row in directions(place, h)]
        if not vals or min(map(order, vals)) >= step:
            return
        i = min(range(h), key=lambda j: order(vals[j]))
        shift = order(vals[i])
        unit = vals[i] >> shift
        # Fraction-free elimination. The determinant multiplier is
        # u^step times a unit to the power h-1.
        for j in range(h):
            if j != i:
                c = vals[j] >> shift
                g[j] = [multiply(unit, x) ^ multiply(c, y) for x, y in zip(g[j], g[i])]
        g[i] = [(x << step) & MASK for x in g[i]]

    def cost():
        return sum(counts[s][h]*order(determinant(blocks[s, h]))
                   for s in range(2) for h in range(3))

    def verify_pairs(edges):
        for s, t, Q in edges:
            for h, k in product(heights, repeat=2):
                if h == 1 and (marks[s] or (k == 1 and marks[t])):
                    continue
                for u in directions(s, h):
                    for v in directions(t, k):
                        assert dot([power_frobenius(x, Q) for x in u], v) & MOD_PI == 0

    previous = []
    record = []
    chosen = set()
    for left, right, q in [(0, 1, 2), (1, 1, 1), (1, 0, 4), (0, 0, 2)]:
        lm, rm = marks[left], marks[right]
        plans, old = weights((counts[left], counts[right]), (lm, rm), q)
        plan = min(range(4), key=lambda i: (plans[i], (i-tie_offset) % 4))
        chosen.add(plan)
        before = cost()
        distinguished = left if plan < 2 else right
        step = GRID//q if plan < 2 else GRID
        for h in heights:
            if h != 1:
                scale(distinguished, h, step)
        if plan == 0 and not lm:
            scale(left, 1, GRID//q)
        if plan == 1:
            v = directions(left, 1)[0]
            for h in heights:
                if h != 1 or not rm:
                    kill(right, h, [power_frobenius(x, q) for x in v], GRID)
        if plan == 2:
            scale(right, 1, GRID)
        if plan == 3:
            v = directions(right, 1)[0]
            for h in heights:
                if h != 1 or (not lm and not rm):
                    kill(left, h, [root_mod_pi(x, q) for x in v], GRID//q)
        assert (cost()-before)*q <= GRID*plans[plan] <= GRID*old
        previous.append((left, right, q))
        record.append((left, right, q, plan, plans[plan]))
        verify_pairs(previous)

    # Rebuild from the original singleton forms. Assemble the scalars first
    # as products and then as the single strongest requirement per block.
    for fuse in (False, True):
        for place, h in blocks:
            blocks[place, h] = [[int(i == j) for j in range(h)] for i in range(h)]
        charges = {block: [] for block in blocks}
        forms = []
        budget = 0
        for left, right, q, plan, charge in record:
            budget += charge * (GRID//q)
            lm, rm = marks[left], marks[right]
            distinguished = left if plan < 2 else right
            for h in heights:
                if h != 1 or plan == 2 or (plan == 0 and not lm):
                    charges[distinguished, h].append(GRID//q if plan < 2 else GRID)
                if plan == 1 and (h != 1 or not rm):
                    form = [power_frobenius(x, q) for x in originals[left][0]]
                    forms.append((right, h, form, GRID))
                if plan == 3 and (h != 1 or not (lm or rm)):
                    form = [root_mod_pi(x, q) for x in originals[right][0]]
                    forms.append((left, h, form, GRID//q))
        for test in forms:
            kill(*test)
        for (place, h), exponents in charges.items():
            scale(place, h, max(exponents, default=0) if fuse else sum(exponents))
        assert all(determinant(g) for g in blocks.values())
        assert cost() <= budget
        verify_pairs(previous)
    return chosen


if __name__ == "__main__":
    policies = set()
    for seed in range(64):
        for tie_offset in range(4):
            policies.update(example(seed, tie_offset))
    assert policies == set(range(4))
    print("512 direct assemblies passed, including 256 using the strongest scalar per block.")
    print("256 sequential matrix experiments passed, 1,024 edge steps, all four policies.")
