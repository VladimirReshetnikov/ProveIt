"""Exact downward matrix-path products on a fixed rooted tree over GF(p).

The public class accepts topologically ordered parent IDs and a matrix per
vertex. Matrices act on row vectors. The root's label supplies the dimension.
The caller supplies a prime p. All classes use only Python's standard library.
"""


def identity(d):
    return [[int(i == j) for j in range(d)] for i in range(d)]


def multiply(a, b, p):
    """The modular product of two nonempty, conformable matrices."""
    columns = list(zip(*b))
    return [[sum(x * y for x, y in zip(row, col)) % p
             for col in columns] for row in a]


def _factor(a, p):
    """Return (inverse,None,None) or (None,L,R) with inner size d-1."""
    d = len(a)
    rows = [row[:] + ident for row, ident in zip(a, identity(d))]
    pivots = []
    for j in range(d):
        r = len(pivots)
        i = next((i for i in range(r, d) if rows[i][j]), None)
        if i is None:
            continue
        rows[r], rows[i] = rows[i], rows[r]
        u = pow(rows[r][j], -1, p)
        rows[r] = [(x * u) % p for x in rows[r]]
        for i, row in enumerate(rows):
            if i != r and row[j]:
                c = row[j]
                rows[i] = [(x - c * y) % p for x, y in zip(row, rows[r])]
        pivots.append(j)
    if len(pivots) == d:
        return [row[d:] for row in rows], None, None
    zeros = d - 1 - len(pivots)
    left = [[row[j] for j in pivots] + [0] * zeros for row in a]
    right = [row[:d] for row in rows[:len(pivots)]]
    right.extend([[0] * d for _ in range(zeros)])
    return None, left, right


class LevelAncestor:
    """Linear construction/space and worst-case constant-time level ancestor.

    Within a logarithmic-size Euler block, a shared +/-1 table locates the
    last occurrence of a depth. Outside the block, one binary jump from its
    boundary followed by one extended-height-ladder lookup suffices.
    """

    def __init__(self, parents):
        self.parents = list(parents)
        n = len(parents)
        if not n or parents[0] != -1:
            raise ValueError("expected a tree rooted at vertex 0")
        kids = [[] for _ in parents]
        depth = [0] * n
        for v in range(1, n):
            u = parents[v]
            if not 0 <= u < v:
                raise ValueError("parent indices must precede their children")
            kids[u].append(v)
            depth[v] = depth[u] + 1
        self.depth = depth

        # A height-maximizing child makes the suffix below any vertex in
        # its primary ladder at least as long as every downward path there.
        height = [0] * n
        heavy = [-1] * n
        heads = [True] * n
        for v in reversed(range(n)):
            if kids[v]:
                w = max(kids[v], key=height.__getitem__)
                heavy[v] = w
                heads[w] = False
                height[v] = height[w] + 1
        self.ladders = []
        self.ladder_id = [0] * n
        self.ladder_pos = [0] * n
        for v in range(n):
            if not heads[v]:
                continue
            base = []
            w = v
            while w != -1:
                base.append(w)
                w = heavy[w]
            above = []
            w = parents[v]
            while w != -1 and len(above) < len(base):
                above.append(w)
                w = parents[w]
            ladder_id = len(self.ladders)
            self.ladders.append(above[::-1] + base)
            for j, w in enumerate(base, len(above)):
                self.ladder_id[w] = ladder_id
                self.ladder_pos[w] = j

        # Build a contour walk, first/last occurrences, and boundary jumps
        # in one DFS. The current root-to-vertex stack supplies 2^i ancestors.
        self.block_size = max(1, ((2 * n - 1).bit_length() - 1) // 3)
        block = self.block_size
        tour = []
        self.first = [-1] * n
        self.last = [-1] * n
        self.jumps = []
        path = [0]
        cursors = [0]

        def visit():
            t = len(tour)
            w = path[-1]
            if self.first[w] == -1:
                self.first[w] = t
            self.last[w] = t
            if t % block == 0:
                d = depth[w]
                self.jumps.append([path[d - (1 << i)] for i in range(d.bit_length())])
            tour.append(w)

        visit()
        while path:
            v = path[-1]
            j = cursors[-1]
            if j < len(kids[v]):
                cursors[-1] = j + 1
                path.append(kids[v][j])
                cursors.append(0)
                visit()
            else:
                path.pop()
                cursors.pop()
                if path:
                    visit()
        self.tour = tour

        # Relative heights have at most 2^(b-1) profiles. Each table stores
        # b rows of O(b) locations. With b <= log_2(2n)/3 this is O(n).
        self.block_tables = []
        profiles = [None] * (1 << block)
        for start in range(0, len(tour), block):
            heights = tuple(depth[v] - depth[tour[start]]
                            for v in tour[start:start + block])
            # The leading one distinguishes profiles of different lengths.
            key = 1
            for left, right in zip(heights, heights[1:]):
                key = (key << 1) | int(right > left)
            if profiles[key] is None:
                row = [-1] * (2 * block + 1)
                table = []
                for pos, level in enumerate(heights):
                    row[block + level] = pos
                    table.append(row[:])
                profiles[key] = table
            self.block_tables.append(profiles[key])

    def at_depth(self, v, target):
        """Ancestor of v whose root depth is target (root has depth 0)."""
        if not 0 <= v < len(self.parents) or not 0 <= target <= self.depth[v]:
            raise ValueError("vertex or target depth out of range")
        block = self.block_size
        b, j = divmod(self.first[v], block)
        start = b * block
        boundary = self.tour[start]
        offset = target - self.depth[boundary]
        if -block <= offset <= block:
            t = self.block_tables[b][j][block + offset]
            if t >= 0:
                return self.tour[start + t]
        distance = -offset
        power = distance.bit_length() - 1
        u = self.jumps[b][power]
        residual = distance - (1 << power)
        return self.ladders[self.ladder_id[u]][self.ladder_pos[u] - residual]

    def is_ancestor(self, x, y):
        return self.first[x] <= self.first[y] <= self.last[x]


class RankPaths:
    """A reusable exact matrix path-product index for any finite prime field.

    parents[0] = -1 and 0 <= parents[v] < v for v > 0. labels[v] is the
    row-action matrix on edge parents[v] -> v. labels[0] is a square matrix
    used only to infer d (ordinarily the identity). Paths may be empty.
    """

    def __init__(self, parents, labels, p):
        if p < 2 or not labels or len(labels) != len(parents):
            raise ValueError("supply a prime and equally many parents and labels")
        self.p = p
        self.d = d = len(labels[0])
        if not d or any(len(a) != d or any(len(row) != d for row in a) for a in labels):
            raise ValueError("expected nonempty, equally sized square labels")
        self.tree = LevelAncestor(parents)
        unit = identity(d)
        self.prefix = [unit]
        self.back = [unit]
        self.component = [0]
        # Component 0 is the root. Each other component ID names its
        # singular incoming edge and its root vertex (head of that edge).
        quotient = [-1]
        self.left = [None]
        self.right = [None]
        bridges = [identity(d - 1)]
        for v, u in enumerate(parents[1:], 1):
            a = [[x % p for x in row] for row in labels[v]]
            inv, left, right = _factor(a, p)
            c = self.component[u]
            if inv is not None:
                self.component.append(c)
                self.prefix.append(multiply(self.prefix[u], a, p))
                self.back.append(multiply(inv, self.back[u], p))
                continue
            self.component.append(len(quotient))
            quotient.append(c)
            self.prefix.append(unit)
            self.back.append(unit)
            if d > 1:
                cap = multiply(self.prefix[u], left, p)
                self.left.append(cap)
                self.right.append(right)
                bridges.append(multiply(self.right[c], cap, p) if c else identity(d - 1))
        self.smaller = None
        if d > 1 and len(quotient) > 1:
            self.smaller = RankPaths(quotient, bridges, p)

    def _validate_path(self, x, y):
        n = len(self.component)
        if not 0 <= x < n or not 0 <= y < n:
            raise ValueError("vertex outside tree")
        if not self.tree.is_ancestor(x, y):
            raise ValueError("x must be an ancestor of y")

    def query(self, x, y):
        """Return the row-action path matrix x -> y for ancestral x,y."""
        self._validate_path(x, y)
        return self._query(x, y)

    def _query(self, x, y):
        c, f = self.component[x], self.component[y]
        if x == y:
            return identity(self.d)
        if c == f:
            return multiply(self.back[x], self.prefix[y], self.p)
        if self.d == 1:
            return [[0]]
        lower = self.smaller
        e = lower.tree.at_depth(f, lower.tree.depth[c] + 1)
        left = multiply(self.back[x], self.left[e], self.p)
        right = multiply(self.right[f], self.prefix[y], self.p)
        if e != f:
            left = multiply(left, lower._query(e, f), self.p)
        return multiply(left, right, self.p)

    def apply(self, x, y, row):
        """Apply the path to a row in O(d^3) field operations."""
        self._validate_path(x, y)
        if len(row) != self.d:
            raise ValueError("incorrect row width")
        return self._apply(x, y, [[a % self.p for a in row]])[0]

    def _apply(self, x, y, vector):
        if x == y:
            return vector
        c, f = self.component[x], self.component[y]
        if c == f:
            vector = multiply(vector, self.back[x], self.p)
            return multiply(vector, self.prefix[y], self.p)
        if self.d == 1:
            return [[0]]
        lower = self.smaller
        e = lower.tree.at_depth(f, lower.tree.depth[c] + 1)
        vector = multiply(vector, self.back[x], self.p)
        vector = multiply(vector, self.left[e], self.p)
        if e != f:
            vector = lower._apply(e, f, vector)
        vector = multiply(vector, self.right[f], self.p)
        return multiply(vector, self.prefix[y], self.p)
