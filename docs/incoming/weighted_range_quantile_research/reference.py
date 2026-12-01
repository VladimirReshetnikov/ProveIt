"""Exact toy implementations of the reductions in the manuscript.

Matrix multiplication defaults to the cubic reference routine. Replace `matmul`
with a correct rectangular product implementation to experiment with other engines.
The published asymptotic exponents use the assumed OpenAI theorem, NOT this Python code.
All endpoints and inner indices are 0-based. Ranges are closed, and weights integral.
"""
from bisect import bisect_left, bisect_right
from dataclasses import dataclass


def matmul(A, B):
    """Integer rectangular product; B is stored by rows."""
    if not A:
        return []
    if not B:
        raise ValueError('inner dimension must be positive')
    return [[sum(a * b for a, b in zip(row, col)) for col in zip(*B)]
            for row in A]


def transpose(rows, width):
    return [list(col) for col in zip(*rows)] if rows else [[] for _ in range(width)]


def inside(point, box):
    return all(lo <= v <= hi for v, (lo, hi) in zip(point, box))


@dataclass
class Node:
    members: tuple
    lo: int
    hi: int
    left: object = None
    right: object = None
    assoc: object = None
    identifier: object = None


class RangeTree:
    """A recursive range tree with a canonical subset at each final-axis node."""
    def __init__(self, points, s, register):
        self.points, self.s = points, s
        self.d = len(points[0])
        self.root = self._build(tuple(range(len(points))), 0, register)

    def _build(self, indices, axis, register):
        ordered = tuple(sorted(indices, key=lambda k: (self.points[k][axis], k)))
        def rec(inds):
            node = Node(inds, self.points[inds[0]][axis], self.points[inds[-1]][axis])
            if len(inds) > 1:
                m = len(inds) // 2
                node.left, node.right = rec(inds[:m]), rec(inds[m:])
            if axis + 1 < self.d:
                node.assoc = self._build(inds, axis + 1, register)
            elif len(inds) >= self.s:
                node.identifier = register(inds)
            return node
        return rec(ordered)

    def query(self, box):
        big, small = [], []
        def rec(node, axis):
            lo, hi = box[axis]
            if hi < node.lo or node.hi < lo or hi < lo:
                return
            if lo <= node.lo and node.hi <= hi:
                if axis + 1 < self.d:
                    rec(node.assoc, axis + 1)
                elif node.identifier is None:
                    small.extend(node.members)
                else:
                    big.append(node.identifier)
                return
            if node.left is not None:
                rec(node.left, axis)
                rec(node.right, axis)
        rec(self.root, 0)
        return big, small


class RangeIntersectionIndex:
    """A[i][k], B[k][j] are coordinate tuples; U,V are signed weights."""
    def __init__(self, A, B, U, V, s, multiply=matmul):
        n = len(A)
        assert n and len(B) == n and 1 <= s <= n
        self.n, self.A, self.B, self.U, self.V = n, A, B, U, V
        left, right = [], []
        def register(rows, weights, ids):
            i = len(rows)
            row = [0] * n
            for k in ids:
                row[k] = weights[k]
            rows.append(row)
            return i
        self.lt = [RangeTree(A[i], s, lambda ids, i=i: register(left, U[i], ids)) for i in range(n)]
        self.rt = [RangeTree([B[k][j] for k in range(n)], s,
                             lambda ids, j=j: register(right, [V[k][j] for k in range(n)], ids))
                   for j in range(n)]
        self.table = multiply(left, transpose(right, n))

    def query(self, i, j, box_a, box_b):
        LA, SA = self.lt[i].query(box_a)
        LB, SB = self.rt[j].query(box_b)
        total = sum(self.table[a][b] for a in LA for b in LB)
        small_a = sorted(SA)
        for k in SA:
            if inside(self.B[k][j], box_b):
                total += self.U[i][k] * self.V[k][j]
        for k in SB:
            pos = bisect_left(small_a, k)
            if (pos == len(small_a) or small_a[pos] != k) and inside(self.A[i][k], box_a):
                total += self.U[i][k] * self.V[k][j]
        return total


class SharedThresholdIndex:
    """Weighted prefix intersections in a common ascending order (or descending).

    Use reverse=True for counts of min(A_ik,B_kj) >= threshold;
    use reverse=False for counts of max(A_ik,B_kj) <= threshold.
    """
    def __init__(self, A, B, U, V, s, reverse=False, multiply=matmul):
        n = len(A)
        assert n and len(B) == n and 1 <= s <= n
        self.n, self.s, self.U, self.V = n, s, U, V
        self.reverse = reverse
        self.key = (lambda x: -x) if reverse else (lambda x: x)
        occ = sorted([(self.key(A[i][k]), 0, i, k) for i in range(n) for k in range(n)] +
                     [(self.key(B[k][j]), 1, j, k) for j in range(n) for k in range(n)])
        self.keys = [x[0] for x in occ]
        self.values = []
        for z, key in enumerate(self.keys):
            if z == 0 or key != self.keys[z-1]:
                self.values.append(-key if reverse else key)
        self.rank_a = [[0] * n for _ in range(n)]
        self.rank_b = [[0] * n for _ in range(n)]  # rank_b[j][k]
        for p, (_, side, endpoint, k) in enumerate(occ, 1):
            (self.rank_b if side else self.rank_a)[endpoint][k] = p
        self.bucket_size = n * s
        self.buckets = []
        for offset in range(0, len(occ), self.bucket_size):
            local_a = [[] for _ in range(n)]
            local_b = [[] for _ in range(n)]
            for p, (_, side, endpoint, k) in enumerate(occ[offset:offset+self.bucket_size], offset+1):
                (local_b if side else local_a)[endpoint].append((p, k))
            def build(ranks, local, weight):
                rows, lookup = [], []
                for endpoint in range(n):
                    cur = [weight(endpoint,k) if ranks[endpoint][k] <= offset else 0 for k in range(n)]
                    inds = [len(rows)]
                    rows.append(cur.copy())
                    for z, (_, k) in enumerate(local[endpoint], 1):
                        cur[k] = weight(endpoint,k)
                        if z % s == 0:
                            inds.append(len(rows)); rows.append(cur.copy())
                    lookup.append(inds)
                return rows, lookup
            X, xa = build(self.rank_a, local_a, lambda i,k: U[i][k])
            Y, yb = build(self.rank_b, local_b, lambda j,k: V[k][j])
            self.buckets.append((offset, local_a, local_b, xa, yb,
                                 multiply(X, transpose(Y,n))))

    def query(self, i, j, threshold):
        n, s = self.n, self.s
        p = bisect_right(self.keys, self.key(threshold))
        if p == 0:
            return 0
        offset, LA, LB, XA, YB, table = self.buckets[(p-1)//self.bucket_size]
        a, b = LA[i], LB[j]
        # bisect tuple with upper index larger than all k
        ca, cb = bisect_right(a, (p, n)), bisect_right(b, (p,n))
        fa, fb = ca//s*s, cb//s*s
        answer = table[XA[i][fa//s]][YB[j][fb//s]]
        cutoff_a = a[fa-1][0] if fa else offset
        for _,k in a[fa:ca]:
            if self.rank_b[j][k] <= p:
                answer += self.U[i][k]*self.V[k][j]
        for _,k in b[fb:cb]:
            if self.rank_a[i][k] <= cutoff_a:
                answer += self.U[i][k]*self.V[k][j]
        return answer

    def select(self, i, j, rank):
        """One-based rank among nonnegative integral weighted multiplicities.

        Descending bottleneck rank for reverse=True; ascending maximum otherwise.
        Raises if rank exceeds the total. Does not check nonnegativity of weights.
        """
        vals = self.values
        if rank < 1 or self.query(i, j, vals[-1]) < rank:
            raise ValueError('rank outside available multiplicity')
        lo, hi = 0, len(vals)-1
        while lo < hi:
            mid = (lo+hi)//2
            if self.query(i,j,vals[mid]) >= rank:
                hi = mid
            else:
                lo = mid+1
        return vals[lo]


def brute(A,B,U,V,i,j,box_a,box_b):
    return sum(U[i][k]*V[k][j] for k in range(len(A))
               if inside(A[i][k],box_a) and inside(B[k][j],box_b))
