"""Mutation check: each seeded defect must make the tests fail.

A test suite that passes proves little until it has been shown to fail for the
right reasons.  Every mutation below removes or bends one mechanism the design
depends on; the run reports which were caught.
"""
import os
import shutil
import subprocess
import sys
import tempfile

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")

MUTATIONS = [
    ("tree.py", "    W = (a * d - b * c) * t.W\n    if a0 < 0 or a1 < 0:                # non-positive map: reversal",
     "    W = t.W\n    if a0 < 0 or a1 < 0:",
     "a lazy map forgets to scale the area by its determinant"),
    ("tree.py", "        n.l = t.r\n        n.r = t.l\n        n.a0, n.a1, n.D0, n.D1, n.W = -a0, -a1, -D0, -D1, -W",
     "        n.l = t.l\n        n.r = t.r\n        n.a0, n.a1, n.D0, n.D1, n.W = -a0, -a1, -D0, -D1, -W",
     "a reversing map does not exchange the children"),
    ("tree.py", "        n.a0, n.a1, n.D0, n.D1, n.W = -a0, -a1, -D0, -D1, -W",
     "        n.a0, n.a1, n.D0, n.D1, n.W = -a0, -a1, -D0, -D1, W",
     "a reversing map does not negate the area"),
    ("tree.py", "    n.M = _compose(m, t.M)\n    return n",
     "    n.M = _compose(t.M, m)\n    return n",
     "pending maps composed in the wrong order"),
    ("tree.py", "        w += x0 * a1 - x1 * a0          # det(D_left, a)",
     "        pass",
     "node area omits the cross term with its own edge"),
    ("tree.py", "            w += r.W + x0 * r.D1 - x1 * r.D0",
     "            w += r.W",
     "node area omits the cross term with the right subtree"),
    ("tree.py", "        e = div(a1 * d, a0)\n", "        e = a1\n",
     "an edge is cut without dividing its rise"),
    ("tree.py", "            rl, rr = split(r, 0, True)\n            return join(l, a0, a1, rl), rr",
     "            return l, join(None, a0, a1, r)",
     "a kink at a cut goes to the wrong side"),
    ("tree.py", "        if p0 + l0 > pos or (p0 + l0 == pos and not incl and l is not None):",
     "        if p0 + l0 > pos:",
     "an arriving prefix swallows the kink it arrives at"),
    ("tree.py", "    if u[0] * w[1] - u[1] * w[0] == 0:\n        a2, u = pop_last(a)",
     "    if False:\n        a2, u = pop_last(a)",
     "concatenation leaves collinear neighbours unmerged"),
    ("tree.py", "    if hl > hr + 1:\n        ll, lr = _kids(l)",
     "    if False:\n        ll, lr = _kids(l)",
     "join does not rebalance a taller left tree"),
    ("tree.py", "    return apply(t.l, t.M), apply(t.r, t.M)",
     "    return t.l, t.r",
     "a pending map is dropped instead of pushed down"),
    ("plq.py", "        return PLQ(self.s0, self.x0, self.x0 * self.s0 - self.v,",
     "        return PLQ(self.s0, self.x0, -self.v,",
     "conjugate value ignores the Fenchel equality"),
    ("plq.py", "        val = self.v + self.s0 * p0 + _half(p0 * p1 - w)",
     "        val = self.v + self.s0 * p0 + _half(p0 * p1)",
     "evaluation ignores the area term"),
    ("plq.py", "        tm = T.apply(tm, (1, 0, div(a1, a0), 1))    # shear what lies under it",
     "        pass",
     "merge does not shear under a quadratic piece"),
    ("plq.py", "        v = v + s0 * a0 + _half(a0 * a1)\n",
     "        v = v + s0 * a0\n",
     "moving the first corner along a quadratic ray miscounts the value"),
    ("plq.py", "        return PLQ(self.x0 + lam * s0, s0, self.v + _half(lam * s0 * s0),",
     "        return PLQ(self.x0 + lam * s0, s0, self.v,",
     "Moreau envelope keeps the old value at the moved corner"),
    ("plq.py", "        return PLQ(-xe, -se, ve, self.rc, self.lc, T.apply(self.t, _NEG))",
     "        return PLQ(-xe, -se, ve, self.lc, self.rc, T.apply(self.t, _NEG))",
     "reflection does not exchange the rays"),
    ("plq.py", "            if b0 != 0 or b1 < -w:",
     "            if False:",
     "kink removal is not validated"),
    ("plq.py", "        rc = INF if hi != INF else f.rc + g.rc",
     "        rc = INF if hi != INF else f.rc",
     "sum forgets one curvature at infinity"),
    ("plq.py", "        lo = -INF if (t == 0 and self.lc == INF) else self.s0 + p1",
     "        lo = self.s0 + p1",
     "subdifferential is bounded at the left end of the domain"),
    ("plq.py", "        if T.count(tf) < T.count(tg):           # recurse over the smaller polyline\n            tf, tg = tg, tf\n", "",
     "merge recurses over the larger argument (a cost defect, not a value defect)"),
]

caught = survived = 0
for fname, old, new, label in MUTATIONS:
    tmp = tempfile.mkdtemp()
    try:
        for d in ("fenchel", "tests"):
            shutil.copytree(os.path.join(ROOT, d), os.path.join(tmp, d),
                            ignore=shutil.ignore_patterns("__pycache__", ".pytest_cache"))
        path = os.path.join(tmp, "fenchel", fname)
        src = open(path).read()
        assert src.count(old) == 1, (label, src.count(old))
        open(path, "w").write(src.replace(old, new))
        r = subprocess.run([sys.executable, "-m", "pytest", "-x", "-q", "-p", "no:cacheprovider",
                            "tests/test_fenchel.py"], cwd=tmp, capture_output=True, text=True,
                           timeout=900)
        ok = r.returncode != 0
        first = ""
        for line in r.stdout.splitlines():
            if line.startswith("FAILED") or line.startswith("ERROR"):
                first = line.split("::")[-1].split(" - ")[0]
                break
        print(f"{'caught  ' if ok else 'SURVIVED'}  {label}" + (f"   [{first}]" if first else ""))
        caught += ok
        survived += not ok
    finally:
        shutil.rmtree(tmp, ignore_errors=True)
print(f"\n{caught} caught, {survived} survived, of {len(MUTATIONS)}")
