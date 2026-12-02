#!/usr/bin/env python3
"""Cross-check of the model-checking game of Section 2.

For random finite Kripke structures and random closed formulas of the modal
mu-calculus in positive normal form, the script compares

  (a) the denotational semantics, computed by naive nested Knaster-Tarski
      iteration, with
  (b) the winning region of Verifier in the parity game G(K, phi) built
      exactly as in Definition 2.1 of the paper (min-parity convention:
      Verifier wins iff the least priority seen infinitely often is even),
      solved by Zielonka's recursive algorithm.

It also checks the size bounds of Lemma 2.2.  Pure Python, no dependencies.
"""
import random
import sys
from itertools import count

sys.setrecursionlimit(100000)

# ---------------------------------------------------------------- formulas
# ('p', i) | ('np', i) | ('and', a, b) | ('or', a, b) | ('dia', a) | ('box', a)
# ('mu', X, a) | ('nu', X, a) | ('var', X)      -- X is a unique integer


def random_formula(rng, size, nprops, scope, fresh):
    """Random formula with about `size` connectives; `scope` = bound variables."""
    if size <= 0:
        choices = ['p', 'np'] + (['var'] * 3 if scope else [])
        c = rng.choice(choices)
        if c == 'var':
            return ('var', rng.choice(scope))
        return (c, rng.randrange(nprops))
    c = rng.choice(['and', 'or', 'dia', 'box', 'mu', 'nu', 'mu', 'nu'])
    if c in ('and', 'or'):
        k = rng.randrange(size)
        return (c, random_formula(rng, k, nprops, scope, fresh),
                random_formula(rng, size - 1 - k, nprops, scope, fresh))
    if c in ('dia', 'box'):
        return (c, random_formula(rng, size - 1, nprops, scope, fresh))
    x = next(fresh)
    return (c, x, random_formula(rng, size - 1, nprops, scope + [x], fresh))


def subformulas(phi, acc=None):
    if acc is None:
        acc = []
    acc.append(phi)
    if phi[0] in ('and', 'or'):
        subformulas(phi[1], acc)
        subformulas(phi[2], acc)
    elif phi[0] in ('dia', 'box'):
        subformulas(phi[1], acc)
    elif phi[0] in ('mu', 'nu'):
        subformulas(phi[2], acc)
    return acc


# ------------------------------------------------------- direct semantics
def semantics(phi, K, env):
    n, succ, lab = K
    t = phi[0]
    if t == 'p':
        return frozenset(s for s in range(n) if phi[1] in lab[s])
    if t == 'np':
        return frozenset(s for s in range(n) if phi[1] not in lab[s])
    if t == 'var':
        return env[phi[1]]
    if t == 'and':
        return semantics(phi[1], K, env) & semantics(phi[2], K, env)
    if t == 'or':
        return semantics(phi[1], K, env) | semantics(phi[2], K, env)
    if t == 'dia':
        a = semantics(phi[1], K, env)
        return frozenset(s for s in range(n) if any(u in a for u in succ[s]))
    if t == 'box':
        a = semantics(phi[1], K, env)
        return frozenset(s for s in range(n) if all(u in a for u in succ[s]))
    cur = frozenset() if t == 'mu' else frozenset(range(n))
    while True:
        env2 = dict(env)
        env2[phi[1]] = cur
        nxt = semantics(phi[2], K, env2)
        if nxt == cur:
            return cur
        cur = nxt


# ------------------------------------------------------- the parity game
def priorities(phi):
    """Priority of each bound variable: nu even, mu odd, non-decreasing along
    the binder tree (parent = nearest enclosing binder)."""
    prio = {}

    def walk(psi, parent):
        t = psi[0]
        if t in ('mu', 'nu'):
            want = 0 if t == 'nu' else 1
            if parent is None:
                p = want
            else:
                p = parent if parent % 2 == want else parent + 1
            prio[psi[1]] = p
            walk(psi[2], p)
        elif t in ('and', 'or'):
            walk(psi[1], parent)
            walk(psi[2], parent)
        elif t in ('dia', 'box'):
            walk(psi[1], parent)

    walk(phi, None)
    return prio


def build_game(phi, K):
    """Positions are (state, id(subformula)).  Returns owner, priority, edges.
    owner 0 = Verifier (Max), 1 = Refuter (Min)."""
    n, succ, lab = K
    subs = subformulas(phi)
    binder = {psi[1]: psi for psi in subs if psi[0] in ('mu', 'nu')}
    prio = priorities(phi)
    top = (max(prio.values()) if prio else 0) + 2      # irrelevant filler
    top += top % 2
    owner, pr, edges = {}, {}, {}
    for psi in subs:
        for s in range(n):
            v = (s, id(psi))
            t = psi[0]
            pr[v] = top
            if t in ('p', 'np'):
                holds = (psi[1] in lab[s]) == (t == 'p')
                owner[v], edges[v], pr[v] = 0, [v], (0 if holds else 1)
            elif t == 'or':
                owner[v], edges[v] = 0, [(s, id(psi[1])), (s, id(psi[2]))]
            elif t == 'and':
                owner[v], edges[v] = 1, [(s, id(psi[1])), (s, id(psi[2]))]
            elif t in ('dia', 'box'):
                owner[v] = 0 if t == 'dia' else 1
                edges[v] = [(u, id(psi[1])) for u in succ[s]]
                if not edges[v]:             # stuck player loses
                    edges[v], pr[v] = [v], (1 if t == 'dia' else 0)
            elif t in ('mu', 'nu'):
                owner[v], edges[v] = 0, [(s, id(psi[2]))]
            else:                            # variable: unfold, carries priority
                owner[v], edges[v] = 0, [(s, id(binder[psi[1]][2]))]
                pr[v] = prio[psi[1]]
    return owner, pr, edges


def attractor(player, target, verts, owner, edges, preds):
    attr = set(target)
    outdeg = {v: sum(1 for u in edges[v] if u in verts) for v in verts}
    stack = list(target)
    while stack:
        u = stack.pop()
        for v in preds[u]:
            if v not in verts or v in attr:
                continue
            if owner[v] == player:
                attr.add(v)
                stack.append(v)
            else:
                outdeg[v] -= 1
                if outdeg[v] == 0:
                    attr.add(v)
                    stack.append(v)
    return attr


def zielonka(verts, owner, pr, edges, preds):
    """Min-parity Zielonka.  Returns (W0, W1): winning regions of the
    even player 0 and the odd player 1 inside the subgame `verts`."""
    if not verts:
        return set(), set()
    p = min(pr[v] for v in verts)
    i = p % 2
    U = {v for v in verts if pr[v] == p}
    A = attractor(i, U, verts, owner, edges, preds)
    W = zielonka(verts - A, owner, pr, edges, preds)
    if not W[1 - i]:
        res = [set(), set()]
        res[i] = set(verts)
        return tuple(res)
    B = attractor(1 - i, W[1 - i], verts, owner, edges, preds)
    W2 = zielonka(verts - B, owner, pr, edges, preds)
    res = [set(), set()]
    res[i] = W2[i]
    res[1 - i] = W2[1 - i] | B
    return tuple(res)


def model_check_by_game(phi, K):
    owner, pr, edges = build_game(phi, K)
    verts = set(owner)
    preds = {v: [] for v in verts}
    for v in verts:
        for u in edges[v]:
            preds[u].append(v)
    W0, _ = zielonka(verts, owner, pr, edges, preds)
    n = K[0]
    nedges = sum(len(e) for e in edges.values())
    return frozenset(s for s in range(n) if (s, id(phi)) in W0), len(verts), nedges, len(set(pr.values()))


def alternation_classes(phi):
    return len(set(priorities(phi).values()))


def main():
    rng = random.Random(20261201)
    trials, mismatches, max_prios = 0, 0, 0
    hist = {}
    for trial in range(4000):
        n = rng.randint(1, 7)
        nprops = 2
        succ = [[u for u in range(n) if rng.random() < 0.35] for _ in range(n)]
        lab = [set(p for p in range(nprops) if rng.random() < 0.5) for _ in range(n)]
        K = (n, succ, lab)
        phi = random_formula(rng, rng.randint(1, 11), nprops, [], count())
        sem = semantics(phi, K, {})
        win, npos, nedges, nprio = model_check_by_game(phi, K)
        nsub = len(subformulas(phi))
        m = sum(len(x) for x in succ)
        assert npos == n * nsub
        assert nedges <= (2 * n + m) * nsub, (nedges, n, m, nsub)
        trials += 1
        d = alternation_classes(phi)
        hist[d] = hist.get(d, 0) + 1
        max_prios = max(max_prios, d)
        if sem != win:
            mismatches += 1
            print('MISMATCH', phi, K, sorted(sem), sorted(win))
    print(f'trials={trials}  mismatches={mismatches}')
    print('distinct variable priorities per formula (count of formulas):',
          dict(sorted(hist.items())))
    print('size bounds |V| = |S||Sub(phi)| and |E| <= (2|S|+|R|)|Sub(phi)| held in all trials')
    assert mismatches == 0
    print('OK')


if __name__ == '__main__':
    main()
