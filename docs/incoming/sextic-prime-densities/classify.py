"""Enumerate sextic Frobenius discrepancies by finite permutation tables.

Usage: python classify.py    (Python 3.10+ and NumPy)
All comparisons and all recorded densities are exact.
"""
from collections import Counter, deque
from fractions import Fraction
from itertools import permutations, combinations_with_replacement
import json
import numpy as np

P = list(permutations(range(6)))
index = {p: i for i, p in enumerate(P)}
M = np.array([[index[tuple(p[j] for j in q)] for q in P] for p in P], dtype=np.int32)
inv = (M == 0).argmax(axis=1)
# CON[g,h] is g*h*g^{-1}.
CON = M[M, inv[:, None]]
one = frozenset([0])


def extend(H, generators, x):
    """Close H under the original generators and the new generator."""
    gens = (*generators, x)
    known = set(H)
    stack = [int(v) for v in M[list(H), x] if v not in H]
    known.update(stack)
    while stack:
        h = stack.pop()
        for g in gens:
            v = int(M[h, g])
            if v not in known:
                known.add(v)
                stack.append(v)
    return frozenset(known)


def subgroups():
    # Every subgroup admits a chain of one-generator extensions of {1}.
    reps = [(one, ())]
    known = {one}
    for H, gens in reps:
        el = sorted(H)
        conj_sets = [frozenset(row) for row in CON[:, el]]
        normalizer = [g for g, S in enumerate(conj_sets) if S == H]
        candidates = set(range(len(P))) - H
        while candidates:
            x = min(candidates)
            # Replacing x by (h*x) conjugated by a normalizer element gives
            # a conjugate generated subgroup. All discarded x are equivalent.
            same = CON[np.ix_(normalizer, M[el, x])]
            candidates.difference_update(same.ravel())
            S = extend(H, gens, x)
            if S not in known:
                reps.append((S, gens + (x,)))
                known.update(frozenset(row) for row in CON[:, sorted(S)])
    transitive = [(H, g) for H, g in reps if len({P[h][0] for h in H}) == 6]
    return sorted(transitive, key=lambda item: (len(item[0]), sorted(item[0]))), known, len(reps)


def cycle_type(p):
    remaining = set(range(len(p)))
    lengths = []
    while remaining:
        x = min(remaining)
        size = 0
        while x in remaining:
            remaining.remove(x)
            size += 1
            x = p[x]
        lengths.append(size)
    return tuple(sorted(lengths))


types = [cycle_type(p) for p in P]
type_ids = {t: i for i, t in enumerate(sorted(set(types)))}


class Quotient:
    def __init__(self, H, N, gens):
        pending = set(H)
        blocks = []
        block_id = {}
        while pending:
            h = min(pending)
            block = [int(y) for y in M[h, sorted(N)]]
            block_id.update((y, len(blocks)) for y in block)
            pending.difference_update(block)
            blocks.append(block)
        representatives = [min(b) for b in blocks]
        self.size = len(blocks)
        self.table = [[block_id[M[h,k]] for k in representatives] for h in representatives]
        self.gens = list(dict.fromkeys(block_id[g] for g in gens if block_id[g] != 0))
        self.fix = [Counter(types[h].count(1) for h in b) for b in blocks]
        self.cyc = [Counter(type_ids[types[h]] for h in b) for b in blocks]
        self.reps = representatives
        self.kernel = N
        self.order = []
        for x in range(self.size):
            y = x
            k = 1
            while y != 0:
                y = self.table[y][x]
                k += 1
            self.order.append(k)
        self.signature = tuple(sorted(Counter(self.order).items()))
        invs = [row.index(0) for row in self.table]
        self.conjugates = [[self.table[self.table[g][x]][invs[g]] for x in range(self.size)]
                           for g in range(self.size)]


def isos(A, B):
    """All isomorphisms up to inner automorphisms of the target."""
    if A.signature != B.signature:
        return
    def search(phi, domain_gens, images, centralizer):
        if len(phi) == A.size:
            yield tuple(phi[i] for i in range(A.size))
            return
        # Choose a generator with few candidate images.
        g = min((x for x in A.gens if x not in phi),
                key=lambda x: B.order.count(A.order[x]))
        candidates = {x for x in range(B.size) if B.order[x] == A.order[g]} - set(phi.values())
        while candidates:
            y = min(candidates)
            candidates.difference_update(B.conjugates[c][y] for c in centralizer)
            new_central = [c for c in centralizer if B.conjugates[c][y] == y]
            S, T = domain_gens + (g,), images + (y,)
            new_phi = dict(phi)
            used = set(phi.values())
            queue = deque(phi)
            consistent = True
            while queue and consistent:
                h = queue.popleft()
                for a,b in zip(S, T):
                    i, j = A.table[h][a], B.table[new_phi[h]][b]
                    if i in new_phi:
                        if new_phi[i] != j:
                            consistent = False
                            break
                    elif j in used:
                        consistent = False
                        break
                    else:
                        new_phi[i] = j
                        used.add(j)
                        queue.append(i)
            if consistent:
                yield from search(new_phi, S, T, new_central)
    yield from search({0:0}, (), (), range(B.size))


def matches(hist1, hist2, phi):
    return sum(sum(v * hist2[j].get(k, 0) for k, v in hist1[i].items())
               for i, j in enumerate(phi))


def run():
    groups, all_subgroups, nc = subgroups()
    print(f'{len(all_subgroups)} subgroups, {nc} conjugacy classes, {len(groups)} transitive classes', flush=True)
    records = []
    for label, (H, gens) in enumerate(groups, 1):
        normals = sorted((N for N in all_subgroups if N <= H
                          and all(frozenset(CON[g, sorted(N)]) == N for g in gens)),
                         key=lambda N: (len(N), sorted(N)))
        Q = [Quotient(H, N, gens) for N in normals]
        records.append((label, H, Q))
        print(f'class {label}: order {len(H)}, generators {list(gens)}, normal subgroups {len(normals)}', flush=True)
    joint = set()
    zero_cases = 0
    spectrum = [Counter(), Counter()]
    best = [Fraction(1), Fraction(1)]
    winners = [[], []]
    pair_table = []
    for (i,H,Qs), (j,J,Rs) in combinations_with_replacement(records, 2):
        local = [Fraction(1), Fraction(1)]
        for A in Qs:
            for B in Rs:
                if A.signature != B.signature:
                    continue
                size = len(H)*len(J)//A.size
                for phi in isos(A,B):
                    diff = size - matches(A.fix, B.fix, phi)
                    typ = size - matches(A.cyc, B.cyc, phi)
                    if diff == 0:
                        assert typ == 0
                        # Equal characters have equal kernels. Modulo the joint
                        # kernel, the subdirect product is a graph isomorphism.
                        assert len(A.kernel) == len(B.kernel) == 1
                        stab = [phi[t] for t,h in enumerate(A.reps) if P[h][0] == 0]
                        assert any(all(P[B.reps[u]][z] == z for u in stab) for z in range(6))
                        zero_cases += 1
                        continue
                    joint.add((Fraction(diff, size), Fraction(typ, size)))
                    for k,num in enumerate((diff,typ)):
                        f = Fraction(num, size)
                        spectrum[k][f] += 1
                        local[k] = min(local[k], f)
                        if f <= best[k]:
                            if f < best[k]:
                                winners[k] = []
                                best[k] = f
                            winners[k].append((i,j, len(H),len(J), A.size,size,diff,typ,
                                              sorted(map(int,A.kernel)),sorted(map(int,B.kernel))))
        pair_table.append([i,j,*map(str,local)])
    boundary = [pair for pair in sorted(joint) if not any(
        other != pair and other[0] <= pair[0] and other[1] <= pair[1] for other in joint)]
    print('equal-character actions checked isomorphic:',zero_cases)
    print('Pareto frontier:',boundary)
    print('minima', *best)
    assert best == [Fraction(1,9),Fraction(1,8)]
    assert boundary == [(Fraction(1,9), Fraction(2,9)),(Fraction(1,8),Fraction(1,8))]
    assert {(u,v) for u,v in joint if u < Fraction(1,8)} == {
        (Fraction(1,9),Fraction(2,9)), (Fraction(1,9),Fraction(4,9))}
    for k, win in enumerate(winners):
        print('winners',k)
        for row in win:
            print(row)
        print('first densities',sorted(spectrum[k])[:10])
    with open('sextic-results.json','w') as f:
        json.dump(dict(subgroups=len(all_subgroups), conjugacy_classes=nc,
                  groups=[dict(label=i, order=len(H), generators=[P[x] for x in gens])
                          for i,(H,gens) in enumerate(groups,1)],
                  joint_spectrum=[list(map(str,pair)) for pair in sorted(joint)],
                  zero_cases=zero_cases, pair_minima=pair_table, minima=list(map(str,best)), winners=winners,
                  spectra=[[str(v) for v in sorted(c)] for c in spectrum]),f,indent=2)


if __name__ == '__main__':
    run()
