#!/usr/bin/env python3
"""Fill paper macros from successful saved verification and structural probes."""

from pathlib import Path
import json

ROOT = Path(__file__).resolve().parents[1]
v = json.loads((ROOT / "results" / "verification.json").read_text())
p = json.loads((ROOT / "results" / "probes.json").read_text())
if not v["successful"] or v["failures"] or v["errors"]:
    raise SystemExit("Verification did not pass; refusing to produce paper statistics.")
c = v["coverage_counts"]
s, d, r = p["stable"][-1], p["recourse"][-1], p["replay"][0]
macros = dict(TestCount=v["tests_run"],
              VersionChecks=c["exact_version_checks"],
              DeltaChecks=c["exact_delta_and_recourse_checks"],
              MonotoneChecks=c["exhaustive_cohort_monotonicity_cases"],
              DriftChecks=c["exact_expected_recourse_bound_cases"],
              MonteCarloDraws=c["counterexample_monte_carlo_draws"] +
                              c["single_cohort_monte_carlo_draws"],
              StableN=s["n"], StableWidth=s["cohort_width"],
              StableVisits=s["visits"], StableAllocations=s["allocations"],
              DenseVisits=d["visits"], ReplayVisits=r["visits"],
              ReplayExchanges=r["exchanges"])
text = "% Generated from results/verification.json and results/probes.json.\n"
for name, value in macros.items():
    formatted = f"{value:,}".replace(",", r"{,}")
    text += rf"\newcommand{{\{name}}}{{{formatted}}}" + "\n"
(ROOT / "results" / "summary.tex").write_text(text)
print("Wrote verified paper statistics.")
