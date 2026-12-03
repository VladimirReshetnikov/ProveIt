"""Mutation check: each seeded defect must make the differential tests fail.

A test suite that passes proves little until it has been shown to fail for the
right reasons.  Every mutation below removes one mechanism the design depends
on; the run reports which were caught.
"""
import os
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = os.path.join(os.path.dirname(__file__), "..")

MUTATIONS = [
    ("pst.py", "if t.slot is not None and t.slot.key.label >= kl:\n            c += d",
     "if False:\n            c += d", "no cpre repair after a gap change"),
    ("pst.py", "c = 0 if t.slot is None else f(bo + t.cpre) - bn",
     "c = t.cpre", "no cpre repair in remap"),
    ("pst.py", "if l.leaf and r.leaf:\n            rank = 1                                # leaf-parent rule",
     "if False:\n            rank = 1", "leaf-parent rank rule dropped"),
    ("pst.py", "((t.slot, t.cpre), (x.slot, x.cpre + l.sum)))\n        w = _unzero(a)",
     "((t.slot, t.cpre), (x.slot, x.cpre)))\n        w = _unzero(a)",
     "rotation forgets to rebase a slot coordinate"),
    ("pst.py", "if s is not None and s == bn - bo:      # moves rigidly with its base",
     "if s is not None:", "remap ignores the base shift"),
    ("pst.py", "if v is not None and v == bn:           # collapses onto its base",
     "if v is not None:", "remap collapses without checking the base"),
    ("pst.py", "if self._better(rec, s):\n            rec, c, s, sc = s, sc, rec, c",
     "if False:\n            pass", "push never displaces a worse slot"),
    ("pst.py", "return _mk(t.rank + 1, l, r, t.slot, t.cpre)",
     "return _mk(t.rank, l, r, t.slot, t.cpre)", "insertion never promotes"),
    ("pst.py", "if rank - s.rank == 2:                      # demote\n            return _mk(rank - 1, l, r, t.slot, t.cpre)",
     "if rank - s.rank == 2:\n            return _mk(rank, l, r, t.slot, t.cpre)",
     "deletion never demotes"),
    ("pst.py", "if s is None or (s.pri.label - thr) * sgn < 0:\n                continue",
     "if s is None:\n                continue", "report ignores the priority threshold"),
    ("pst.py", "root, _ = self._add_gap(root, i + 1, g)",
     "pass", "deleted leaf's gap not handed to its successor"),
    ("eim.py", "_PL.report(self._L, -INF, b, _PH.key_at(H, j).label, out)",
     "_PL.report(self._L, -INF, b, _PH.key_at(H, min(j + 1, H.cnt - 1)).label, out)",
     "stab uses the wrong threshold handle"),
    ("om.py", "y = Handle(x.label + ((hi - x.label) >> 1))",
     "y = Handle(x.label)", "arena hands out a duplicate label"),
]

DRIVER = """
import sys
sys.path.insert(0, {root!r})
import tests.test_eim as T
T.run(1, 300, 12, (4, 2, 3, 2))
T.run(2, 300, 300, (5, 2, 3, 1))
T.run(3, 300, 40, (2, 6, 2, 1))
T.test_height_bound()
"""

caught = survived = 0
# Equivalent mutant: for the shipped delete_gap map the base of a collapsing
# subtree always lands on the collapse point, so the guard is redundant there.
# It is kept because remap() accepts any weakly monotone map.
expected_survivors = {"remap collapses without checking the base"}
for fname, old, new, label in MUTATIONS:
    if new is None:
        continue
    tmp = tempfile.mkdtemp()
    try:
        shutil.copytree(os.path.join(ROOT, "elastic"), os.path.join(tmp, "elastic"))
        shutil.copytree(os.path.join(ROOT, "tests"), os.path.join(tmp, "tests"))
        open(os.path.join(tmp, "tests", "__init__.py"), "w").close()
        path = os.path.join(tmp, "elastic", fname)
        src = open(path).read()
        assert src.count(old) == 1, (label, src.count(old))
        open(path, "w").write(src.replace(old, new))
        r = subprocess.run([sys.executable, "-c", DRIVER.format(root=tmp)],
                           capture_output=True, text=True, timeout=600)
        failed = r.returncode != 0
        sig = ""
        if failed:
            lines = [l for l in r.stderr.strip().splitlines() if l.strip()]
            sig = lines[-1][:70] if lines else ""
        ok = failed != (label in expected_survivors)
        caught += failed
        survived += not failed
        print(f"{'caught  ' if failed else 'survived'}  {'' if ok else '!! '}{label}  {sig}")
    finally:
        shutil.rmtree(tmp)
print(f"\n{caught} caught, {survived} survived "
      f"(expected survivors: {len(expected_survivors)})")
