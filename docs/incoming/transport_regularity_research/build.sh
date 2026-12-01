#!/usr/bin/env bash
set -euo pipefail

artifact_dir="$(CDPATH= cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
cd "$artifact_dir"

run_verification=false
run_figures=false
for argument in "$@"; do
  case "$argument" in
    --verify) run_verification=true ;;
    --figures) run_figures=true ;;
    --help|-h)
      cat <<'HELP'
Usage: bash build.sh [--verify] [--figures]
  --verify   Regenerate verification/exact_checks.json with exact rational checks.
  --figures  Regenerate the supplied PDF/SVG/PNG figures.
The paper is compiled with two pdflatex passes. No packages are downloaded.
HELP
      exit 0
      ;;
    *) echo "Unknown argument: $argument" >&2; exit 2 ;;
  esac
done

if "$run_verification"; then
  command -v python3 >/dev/null || { echo "python3 is required for --verify." >&2; exit 1; }
  mkdir -p verification
  python3 code/verify_geometry.py > verification/exact_checks.json
fi

if "$run_figures"; then
  command -v python3 >/dev/null || { echo "python3 is required for --figures." >&2; exit 1; }
  python3 code/make_figures.py
fi

command -v pdflatex >/dev/null || {
  echo "pdflatex is required. Use an existing TeX installation with the manuscript packages." >&2
  exit 1
}
pdflatex -interaction=nonstopmode -halt-on-error transport_regularity.tex
pdflatex -interaction=nonstopmode -halt-on-error transport_regularity.tex

