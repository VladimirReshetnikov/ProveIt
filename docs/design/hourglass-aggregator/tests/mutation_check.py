"""Seeded-defect check of the test suite.

Each mutant is src/hourglass.py with one line changed in a way that breaks
the algorithm.  A mutant is "caught" if the differential test raises.

Run:  python3 tests/mutation_check.py
"""

import os
import sys
import types

HERE = os.path.dirname(os.path.abspath(__file__))
SRC = os.path.join(HERE, "..", "src", "hourglass.py")
sys.path.insert(0, HERE)

import test_hourglass as T  # noqa: E402

MUTANTS = [
    ("flip keeps a value that expires exactly at the flip",
     "survivors = [it for it in items if it[0] > t]",
     "survivors = [it for it in items if it[0] >= t]"),
    ("drain keeps a value that expires exactly now",
     "            if exp[mid] > t:",
     "            if exp[mid] >= t:"),
    ("chain built in increasing expiry order",
     "survivors.sort(key=_expiry, reverse=True)",
     "survivors.sort(key=_expiry)"),
    ("flip always reuses the running sum, even after dropping values",
     "        last = g - 1 if dropped == 0 else g          # the full sum is already known",
     "        last = g - 1; dropped_ = dropped; dropped = 0"),
    ("drain does not invalidate the cached total",
     "        self._tour.set(j, chain[-1])\n        self._tot_valid = False\n\n\ndef",
     "        self._tour.set(j, chain[-1])\n\n\ndef"),
    ("insert does not add to the cached total",
     "            self._tot = value if tot is None else self.op(tot, value)",
     "            self._tot = value if tot is None else tot"),
    ("anchor level computed from expiry - 1",
     "j = (now ^ expiry).bit_length() - 1          # highest differing bit",
     "j = max(0, (now ^ (expiry - 1)).bit_length() - 1)"),
    ("anchor centre rounded one level too coarsely",
     "m = (expiry >> j) << j                       # roundest instant of (now, expiry]",
     "m = (expiry >> (j + 1)) << (j + 1)"),
    ("draining level waits for its latest expiry",
     "        self._due[j] = exp[-1]\n        self._tour.set(j, chain[-1])",
     "        self._due[j] = exp[0]\n        self._tour.set(j, chain[-1])"),
    ("flipped level waits for its latest expiry",
     "self._due[j] = self._exp[j][-1]",
     "self._due[j] = self._exp[j][0]"),
    ("insert does not lower the earliest due instant",
     "            if m < self._min_due:",
     "            if False:"),
    ("tournament marking stops below the root",
     "        while k and not dirty[k]:",
     "        while k > 1 and not dirty[k]:"),
    ("tournament repair ignores a dirty left child",
     "            if dirty[left]:\n                self._clean(left)",
     "            if False:\n                self._clean(left)"),
    ("tournament drops the right operand",
     "            val[k] = self.op(a, b)",
     "            val[k] = a"),
    ("clearing a level leaves its leaf in the tournament",
     "        self._tour.set(j, None)\n        self._tot_valid = False\n\n    def _flip",
     "        self._tot_valid = False\n\n    def _flip"),
    ("drain forgets to truncate the chain",
     "        del chain[lo:]\n",
     ""),
]


def load(source):
    mod = types.ModuleType("hourglass_mutant")
    exec(compile(source, "hourglass_mutant.py", "exec"), mod.__dict__)
    return mod


def survives(mod):
    """True if the mutant passes the differential test."""
    original = T.Hourglass
    T.Hourglass = mod.Hourglass
    try:
        seed = 0
        for monoid in ("sum", "max"):
            for kind in ("fifo", "uniform", "loguniform", "tiny", "mixed"):
                for scale, gap in ((1, 1), (5, 3), (64, 10), (1000, 300)):
                    for start in (0, 2**20 - 3, 2**40 + 12345):
                        seed += 1
                        T.run_differential(seed, monoid, kind, 300, scale, gap, start)
        return True
    except Exception:
        return False
    finally:
        T.Hourglass = original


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
