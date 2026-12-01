#!/usr/bin/env sh
set -eu
research_dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$research_dir"
python3 code/verify_determinant.py
python3 code/check_recovery.py
python3 code/check_witt_counts.py > code/witt_counts.json
printf '%s\n' 'All three finite-check scripts completed successfully.'
