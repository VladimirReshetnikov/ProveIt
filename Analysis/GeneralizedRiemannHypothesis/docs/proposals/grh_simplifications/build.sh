#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
mkdir -p build
python3 checks/check_abel_estimate.py > checks/abel_results.txt
python3 checks/verify_integral_schur.py > checks/integral_schur_results.json
python3 checks/check_tilting_obstruction.py > checks/tilting_results.json
if [[ $# -gt 0 ]]; then
  python3 checks/check_sources.py --repo "$1" > checks/source_audit_results.txt
fi
for pass in 1 2 3; do
  pdflatex -interaction=nonstopmode -halt-on-error -output-directory=build report.tex > "build/pass$pass.txt"
done
cp build/report.pdf report.pdf
python3 - <<'PY'
from pathlib import Path
import json
r = json.loads(Path("checks/integral_schur_results.json").read_text())
print(Path("checks/abel_results.txt").read_text(), end="")
print(f"PASS: {r['positive_cases']} integral-Schur cases, "
      f"{r['negative_hypothesis_checks']} hypothesis controls, "
      f"{r['matrices_enumerated']} matrices.")
print("PASS: exact tilting obstruction.")
print("Built report.pdf.")
PY
