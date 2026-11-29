#!/usr/bin/env bash
# Run with 'lake env bash /absolute/path/to/checks/replay_lean.sh'
# from the configured GRH project or its pinned Mathlib checkout.
set -euo pipefail
dossier_dir=$(cd "$(dirname "$0")/.." && pwd)
build_dir=$(mktemp -d)
trap 'rm -rf -- "$build_dir"' EXIT
export LEAN_PATH="$build_dir${LEAN_PATH:+:$LEAN_PATH}"
cd "$dossier_dir/lean"
lean --version
for name in CommonFactor CyclicDefect CyclicNumerator DivisorReflection FejerFiber KernelAgreement MeansFromRecurrence MomentDetection ReducedRatio ResolventDet RatioSynthesis CyclicPolynomial; do
  echo "$name.lean"
  lean -o "$build_dir/$name.olean" "$name.lean"
done
