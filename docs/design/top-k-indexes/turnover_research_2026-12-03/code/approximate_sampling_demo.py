"""Small approximate exponential-race demo; not an exact random sampler.

random.expovariate generates finite floating-point clocks. We explicitly
convert those approximations to Fractions before passing them to the exact
structural engine. No distributional accuracy guarantee is asserted here.
See exact_sampling.py for an exact lazy random-bit comparison implementation.
"""

from fractions import Fraction as F
from pathlib import Path
import json
import random

from turnover import RangeAffine, Version


def main():
    rng = random.Random(20261203)
    n, k = 24, 6
    weights = {i: F(1 + i % 7) for i in range(n)}
    rounded_clocks = {i: F.from_float(rng.expovariate(1.0)) for i in range(n)}
    version = Version.build({i: rounded_clocks[i] / weights[i] for i in range(n)}, k)
    result = version.transaction((RangeAffine(8, 20, F(1, 3), 0),))
    report = {
        "method": "APPROXIMATE: finite-floating-point exponential draws, then exact rational index operations",
        "n": n, "k": k,
        "update": "Multiply weights of keys 8 <= i < 20 by three, reusing the same clocks",
        "selected_before": list(dict(version.selected_items())),
        "selected_after": list(dict(result.version.selected_items())),
        "entered": list(result.entered), "exited": list(result.exited),
        "index_stats": result.stats.to_dict(),
        "qualification": "Related versions are coupled, not independent. This rounded demo is not evidence of exact sampling or of an optimal coupling.",
    }
    path = Path(__file__).resolve().parents[1] / "results" / "approximate_sampling_demo.json"
    path.parent.mkdir(exist_ok=True)
    path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
