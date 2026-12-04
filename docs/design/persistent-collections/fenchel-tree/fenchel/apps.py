"""Three small solvers written against the function type.

They are here as executable documentation of how the operations compose, and
as end-to-end tests; none of them improves on the best specialised algorithm
for its problem.  All three keep every intermediate function, which costs
O(log n) extra space per step because versions share structure.
"""

from fractions import Fraction

from .plq import PLQ, INF
from .tree import div


def _tidy(z):
    """Whole fractions as integers, for readable results."""
    return z.numerator if isinstance(z, Fraction) and z.denominator == 1 else z


def _sq(w, y):
    return div(w * y * y, 2)


def _loss(h, y, w, loss):
    if loss == "l2":                            # w (b - y)^2 / 2
        return h.add_quadratic(w, -w * y, _sq(w, y))
    if loss == "l1":                            # w |b - y|
        return h.add_abs(y, w)
    raise ValueError(loss)


def isotonic(y, w=None, loss="l2", sizes=None):
    """Minimise sum_i w_i loss(b_i - y_i) subject to b_1 <= ... <= b_n.

    Forward:  h_1 = loss_1,  h_k = loss_k + prefix_min(h_{k-1}).
    Backward: b_n = argmin h_n,  b_k = min(b_{k+1}, argmin h_k).
    """
    n = len(y)
    w = [1] * n if w is None else w
    hs = []
    h = None
    for k in range(n):
        base = PLQ.zero() if h is None else h.prefix_min()
        h = _loss(base, y[k], w[k], loss)
        hs.append(h)
        if sizes is not None:
            sizes.append(len(h))
    b = [None] * n
    b[-1] = hs[-1].argmin()[0]
    for k in range(n - 2, -1, -1):
        b[k] = min(b[k + 1], hs[k].argmin()[0])
    return [_tidy(z) for z in b]


def fused_lasso(y, lam, w=None, sizes=None):
    """Minimise sum_i w_i (b_i - y_i)^2 / 2 + lam sum_i |b_{i+1} - b_i|.

    Forward:  h_k = q_k + (h_{k-1} infconv lam|.|), and the infimal convolution
              with lam|.| is clamp_slopes(-lam, lam).
    Backward: b_k minimises h_k(b) + lam |b - b_{k+1}|; it is b_{k+1} itself
              unless the slope of h_k there leaves [-lam, lam], in which case
              it is the point where the slope equals the violated bound, read
              off the conjugate.
    """
    n = len(y)
    w = [1] * n if w is None else w
    hs = []
    h = None
    for k in range(n):
        base = PLQ.zero() if h is None else h.clamp_slopes(-lam, lam)
        h = base.add_quadratic(w[k], -w[k] * y[k], _sq(w[k], y[k]))
        hs.append(h)
        if sizes is not None:
            sizes.append(len(h))
    b = [None] * n
    b[-1] = hs[-1].argmin()[0]
    for k in range(n - 2, -1, -1):
        c = b[k + 1]
        lo, hi = hs[k].subdiff(c)
        if lo > lam:
            b[k] = hs[k].conj().subdiff(lam)[1]
        elif hi < -lam:
            b[k] = hs[k].conj().subdiff(-lam)[0]
        else:
            b[k] = c
    return [_tidy(z) for z in b]


def dispatch(costs, demand):
    """Split ``demand`` among units with convex cost functions ``costs`` so
    that the total cost is least.  Returns (total cost, price, allocation).

    The aggregate cost is the infimal convolution of the unit costs; the
    price is its slope at the demand; each unit produces where its own
    marginal cost equals the price, which is a query on its conjugate.
    """
    layer = list(costs)
    while len(layer) > 1:                       # balanced reduction
        nxt = [layer[i].infconv(layer[i + 1]) for i in range(0, len(layer) - 1, 2)]
        if len(layer) % 2:
            nxt.append(layer[-1])
        layer = nxt
    total = layer[0]
    sd = total.subdiff(demand)
    if sd is None:
        raise ValueError("demand cannot be met")
    lo, hi = sd
    price = lo if lo != -INF else (hi if hi != INF else 0)
    spans = []
    for c in costs:
        dlo, dhi = c.domain()
        a, b = c.conj().subdiff(price)          # outputs at which marginal cost = price
        spans.append((max(a, dlo), min(b, dhi)))
    alloc = [a for a, b in spans]
    rest = demand - sum(alloc)
    for i, (a, b) in enumerate(spans):          # hand out the slack inside the ties
        give = min(rest, b - a)
        alloc[i] += give
        rest -= give
    assert rest == 0
    return _tidy(total.eval(demand)), _tidy(price), [_tidy(a) for a in alloc]
