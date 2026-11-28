#!/usr/bin/env bash
# Run under "lake env" for the pinned grh project or the pinned Mathlib checkout.
set -euo pipefail
archive_dir=$(cd -- "$(dirname -- "$0")/.." && pwd)
proof_build=$(mktemp -d)
trap 'rm -rf -- "$proof_build"' EXIT
# Lake may supply paths relative to the starting checkout. Preserve their
# meaning when Lean changes to the directory containing the extracted files.
IFS=: read -r -a lake_paths <<< "${LEAN_PATH:-}"
export LEAN_PATH="$proof_build"
for entry in "${lake_paths[@]}"; do
    if [[ -n "$entry" ]]; then
        LEAN_PATH="$LEAN_PATH:$(realpath -m -- "$entry")"
    fi
done
lean --version
cd -- "$archive_dir/lean"
modules=(ConditionalContent ConditionalHaar Incidence OpenContent Slicing BilinearLaw CompactBoxLaw PivotAverage)
for proof in "${modules[@]}"; do
    echo "Elaborating $proof"
    lean -o "$proof_build/$proof.olean" "$proof.lean"
done
for proof in "${modules[@]}"; do
    echo "Replaying $proof"
    leanchecker "$proof"
done
echo "All supplied Lean modules passed."
