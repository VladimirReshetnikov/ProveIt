#!/usr/bin/env bash
# Run in an environment with Lean 4.35.0, Python 3 and SymPy.
set -euo pipefail
cd "$(dirname "$0")"
lean --version
build_dir=$(mktemp -d)
trap 'rm -rf "$build_dir"' EXIT
for module in TraceOne SeedKernel NullFrameCore; do
    echo "Checking ${module}.lean"
    lean -o "$build_dir/$module.olean" "$module.lean"
done
python3 check_seed.py
python3 check_null_frames.py
if [[ $# -eq 1 ]]; then
    python3 check_sources.py "$1"
fi
