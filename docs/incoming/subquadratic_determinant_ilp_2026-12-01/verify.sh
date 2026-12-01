#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
python3 code/test_geometry.py
python3 code/run_validation.py
python3 code/test_dense_reduction.py
