#!/usr/bin/env bash
set -euo pipefail
if [ "$#" -ne 1 ]; then
  echo 'Usage: bash scripts/verify_lean.sh /path/to/mathlib4' >&2
  exit 2
fi
artifact_root=$(cd -- "$(dirname -- "$0")/.." && pwd)
mathlib_dir=$(cd -- "$1" && pwd)
expected_mathlib=56a005855ea17e0b0958f73ec801ae140b0a1679
actual_mathlib=$(git -C "$mathlib_dir" rev-parse HEAD)
if [ "$actual_mathlib" != "$expected_mathlib" ]; then
  echo 'Mathlib revision does not match the review.' >&2
  exit 1
fi
cd -- "$mathlib_dir"
lake env lean "$artifact_root/artifacts/AugmentationFactor.lean"
lake env lean "$artifact_root/artifacts/CommonImageLimit.lean"
if [ -f "$artifact_root/artifacts/SelfAdjointReduction.lean" ]; then
  lake env lean "$artifact_root/artifacts/SelfAdjointReduction.lean"
fi
