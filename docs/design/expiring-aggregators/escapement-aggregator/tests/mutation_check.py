"""Seeded-defect check of the test suite.

Each mutant is src/escapement.py with one line changed in a way that breaks
the algorithm.  A mutant is "caught" if the differential test raises.

Run:  python3 tests/mutation_check.py
"""

import os
import sys
import types

HERE = os.path.dirname(os.path.abspath(__file__))
SRC = os.path.join(HERE, "..", "src", "escapement.py")
sys.path.insert(0, HERE)

import test_escapement as T  # noqa: E402

MUTANTS = [
    ("chain keeps a value that expires exactly now",
     "while p < n and offs[p] <= x:",
     "while p < n and offs[p] < x:"),
    ("chain built as prefix sums",
     "for i in range(len(offs) - 1, -1, -1):",
     "for i in range(len(offs)):"),
    ("block of expiry computed from e + 1 instead of e - 1",
     "j = (e - 1) // b              # block of the last instant at which v is alive",
     "j = (e + 1) // b"),
    ("value for the next block is not added to the rest of the current one",
     "inner.insert(v, inner.n)          # the rest of the current block",
     "pass"),
    ("far value registered one block short",
     "mid.insert(v, j)                  # block instants i .. j-1",
     "mid.insert(v, j - 1)"),
    ("cache of the block-level segment not extended on insert",
     "mid.cache = v if mid.cache is None else op(mid.cache, v)",
     "pass"),
    ("segment of the previous block survives the boundary",
     "        self.inner = None\n        bag = None",
     "        bag = None"),
    ("bucket offset taken relative to the current block",
     "o = e - j * b",
     "o = e - i * b"),
    ("bucket overwritten instead of combined",
     "bag[o] = v if old is None else op(old, v)",
     "bag[o] = v"),
    ("segment total ignores the chain",
     "            v = ch.value()",
     "            v = None"),
    ("top level: cached total not extended on insert",
     "self._cache = value if self._cache is None else op(self._cache, value)",
     "pass"),
    ("top level: an expiry in the current epoch leaves the cached total valid",
     "            if self._inner is not None and self._inner.advance(x):\n                self._valid = False",
     "            if self._inner is not None and self._inner.advance(x):\n                pass"),
    ("an expiry in the chain is not reported to the owner",
     "            if self.chain is not None and self.chain.advance(x):\n                changed = True\n            return changed",
     "            if self.chain is not None:\n                self.chain.advance(x)\n            return changed"),
    ("a block boundary is reported as no change",
     "        changed = self.inner is not None or self.chain is not None\n",
     "        changed = False\n"),
    ("block-level segment: an expiry does not refresh its cache",
     "        if mid is not None and mid.advance(i1):\n            changed = True\n            mid.cache = mid.total()",
     "        if mid is not None and mid.advance(i1):\n            changed = True"),
    ("top level: long value registered one epoch too long",
     "far.insert(value, j)",
     "far.insert(value, j + 1)"),
    ("top level: value for the next epoch not added to the rest of this one",
     "inner.insert(value, w)",
     "pass"),
    ("segment clock not updated",
     "        self.c = c\n        x = c - i1 * b",
     "        x = c - i1 * b"),
    ("new chain is not moved to the position inside the block",
     "            self.chain = _Chain(self.op, bag)\n            if self.chain.advance(x):",
     "            self.chain = _Chain(self.op, bag)\n            if False:"),
    ("block-level segment advanced to the previous block",
     "mid.advance(i1)",
     "mid.advance(max(mid.c, i1 - 1))"),
    ("advance inside a block does not move the chain",
     "            if self.chain is not None and self.chain.advance(x):\n                changed = True\n            return changed",
     "            return changed"),
    ("values that live to the end of a segment are dropped",
     "            self.end = v if self.end is None else op(self.end, v)\n            return",
     "            return"),
]


def load(source):
    mod = types.ModuleType("escapement_mutant")
    exec(compile(source, "escapement_mutant.py", "exec"), mod.__dict__)
    return mod


def survives(mod):
    """True if the mutant passes the differential test."""
    original = T.Escapement
    T.Escapement = mod.Escapement
    try:
        seed = 0
        for monoid in ("sum", "max"):
            for kind in ("uniform", "loguniform", "tiny", "long", "edge", "fifo"):
                for w in (5, 64, 100, 300, 2000):
                    for order in (1, 2, 3):
                        for jump in (1, 7, 2 * w):
                            seed += 1
                            T.run_differential(seed, monoid, kind, w, order, 400,
                                               start=(seed % 2) * 99991, jump=jump)
        return True
    except Exception:
        return False
    finally:
        T.Escapement = original


def main():
    source = open(SRC).read()
    assert survives(load(source)), "the unmodified source must pass"
    caught = 0
    for name, old, new in MUTANTS:
        assert source.count(old) == 1, "mutation site not unique: " + name
        ok = not survives(load(source.replace(old, new)))
        caught += ok
        print("caught  " if ok else "MISSED  ", name)
    print("%d of %d seeded defects caught" % (caught, len(MUTANTS)))
    return 0 if caught == len(MUTANTS) else 1


if __name__ == "__main__":
    sys.exit(main())
