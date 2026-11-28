#!/usr/bin/env bash
# Usage: ./verify_lean.sh /path/to/ProveIt/Analysis/GeneralizedRiemannHypothesis/Lean/grh
set -euo pipefail
bundle_dir=$(cd "$(dirname "$0")" && pwd)
project_dir=$(cd "${1:?Pass the grh project directory with its pinned mathlib installed}" && pwd)
check_dir=$(mktemp -d)
trap 'rm -rf "$check_dir"' EXIT
cd "$project_dir"
test "$(cat lean-toolchain)" = 'leanprover/lean4:v4.35.0'
math_path=$(lake env printenv LEAN_PATH)
tool_bin=$(lake env lean --print-prefix)/bin
export PATH="$tool_bin:$PATH"
export LEAN_PATH="$check_dir:${GRH_EXTRA_LEAN_PATH:+$GRH_EXTRA_LEAN_PATH:}$math_path"
lean --version
for f in green/SocleSupport green/StableEnd green/LineProjection green/GaussianCoefficients green/HallPolynomial fibres/RamifiedArray cm/SectionCertificate; do
    module=${f##*/}
    cp "$bundle_dir/$f.lean" "$check_dir/$module.lean"
    (
        cd "$check_dir"
        lean -o "$module.olean" "$module.lean"
        leanchecker "$module"
    )
    echo "Compiled and replayed $module."
done
