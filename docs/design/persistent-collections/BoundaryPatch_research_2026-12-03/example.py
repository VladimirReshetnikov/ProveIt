from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent / "src"))
from boundarypatch import Baseline

base = Baseline.build([0, 1, 0, 1, 0, 1], alphabet_size=2)
v0 = base.initial()
zero = base.paint_token(0)
v1 = v0.paint_with(0, 6, zero)
assert list(v1.dirty_runs()) == [(1, 2), (3, 4), (5, 6)]
v2 = v1.restore(2, 5)
assert list(v2.dirty_runs()) == [(1, 2), (5, 6)]
v3 = v2.copy_from(v0, 0, 3)
assert list(v3.dirty_runs()) == [(5, 6)]
assert v0.materialize() == [0, 1, 0, 1, 0, 1]
for name, v in [("reference", v0), ("paint", v1), ("restore", v2), ("copy", v3)]:
    print(name, v.materialize(), list(v.dirty_runs()))

