#!/usr/bin/env bash
# Invoke inside the upstream Lake environment.
set -euo pipefail
bundle="$(cd "$(dirname "$0")/.." && pwd)"
output_dir="$(mktemp -d)"
trap 'rm -rf "$output_dir"' EXIT
export LEAN_PATH="$output_dir${LEAN_PATH:+:$LEAN_PATH}"
lean --version
for module in AdditionLaw SourceInterfaces ParitySourceCheck GlobalDuplication Quartic QuarticNorm JetBasis OrdinaryPoint; do
  echo "Checking $module"
  lean -R "$bundle/lean" -o "$output_dir/$module.olean" "$bundle/lean/$module.lean"
done
