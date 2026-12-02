"""
Minimal straight-line programs (arithmetic circuits) over the field K = Q(eps),
used to execute the constructions of the paper on small examples and to count gates.

A circuit is a list of nodes.  A node is one of
    ('var', name)            input: a variable            (free)
    ('const', c)             input: a constant of K       (free)
    ('+', i, j) ('-', i, j) ('*', i, j)   a gate           (cost 1)
Size = number of gates, exactly as in Section 2 of the paper.
"""
import sympy as sp

eps = sp.Symbol('eps')


class SLP:
    def __init__(self):
        self.nodes = []
        self._var = {}

    # -- construction -------------------------------------------------------
    def var(self, name):
        if name not in self._var:
            self.nodes.append(('var', name))
            self._var[name] = len(self.nodes) - 1
        return self._var[name]

    def const(self, c):
        self.nodes.append(('const', sp.sympify(c)))
        return len(self.nodes) - 1

    def op(self, o, i, j):
        assert o in '+-*' and 0 <= i < len(self.nodes) and 0 <= j < len(self.nodes)
        self.nodes.append((o, i, j))
        return len(self.nodes) - 1

    def add(self, i, j): return self.op('+', i, j)
    def sub(self, i, j): return self.op('-', i, j)
    def mul(self, i, j): return self.op('*', i, j)

    def size(self):
        return sum(1 for nd in self.nodes if nd[0] in '+-*')

    # -- semantics ----------------------------------------------------------
    def evaluate(self, out, symbols):
        """Polynomial computed at node `out`, as an expanded sympy expression in the
        given symbols (dict name -> sympy symbol), coefficients in Q(eps)."""
        val = [None] * (out + 1)
        for idx in range(out + 1):
            nd = self.nodes[idx]
            if nd[0] == 'var':
                val[idx] = symbols[nd[1]]
            elif nd[0] == 'const':
                val[idx] = nd[1]
            else:
                a, b = val[nd[1]], val[nd[2]]
                r = a + b if nd[0] == '+' else a - b if nd[0] == '-' else a * b
                val[idx] = sp.expand(r)
        return val[out]

    # -- composition --------------------------------------------------------
    def embed(self, src, out, mapping):
        """Copy the sub-circuit of `src` below node `out` into self.  `mapping` sends
        variable names of src to node indices of self.  Every gate of src below `out`
        is copied (no sharing, no constant folding), so the cost is at most src.size()."""
        new = {}
        for idx in range(out + 1):
            nd = src.nodes[idx]
            if nd[0] == 'var':
                new[idx] = mapping[nd[1]]
            elif nd[0] == 'const':
                new[idx] = self.const(nd[1])
            else:
                new[idx] = self.op(nd[0], new[nd[1]], new[nd[2]])
        return new[out]


def truncate(src, out, D):
    """Lemma 3.1.  Returns (slp, node) computing the sum of the homogeneous components
    of degree <= D of the polynomial at node `out` of src (degree with respect to all
    variables of src).  Size <= (D+1)^2 * (src.size() + 1)."""
    T = SLP()
    comp = {}
    for idx in range(out + 1):
        nd = src.nodes[idx]
        if nd[0] == 'var':
            c = [T.const(0) for _ in range(D + 1)]
            if D >= 1:
                c[1] = T.var(nd[1])
            comp[idx] = c
        elif nd[0] == 'const':
            c = [T.const(0) for _ in range(D + 1)]
            c[0] = T.const(nd[1])
            comp[idx] = c
        elif nd[0] in '+-':
            a, b = comp[nd[1]], comp[nd[2]]
            comp[idx] = [T.op(nd[0], a[j], b[j]) for j in range(D + 1)]   # D+1 gates
        else:
            a, b = comp[nd[1]], comp[nd[2]]
            c = []
            for j in range(D + 1):                                       # 2j+1 gates
                acc = T.mul(a[0], b[j])
                for u in range(1, j + 1):
                    acc = T.add(acc, T.mul(a[u], b[j - u]))
                c.append(acc)
            comp[idx] = c
    c = comp[out]
    acc = c[0]
    for j in range(1, D + 1):                                            # D gates
        acc = T.add(acc, c[j])
    return T, acc
