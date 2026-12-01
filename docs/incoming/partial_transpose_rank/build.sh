#!/usr/bin/env bash
set -euo pipefail

cd -- "$(dirname -- "${BASH_SOURCE[0]}")"

for option in "$@"; do
  case "$option" in
    --checks)
      python3 checks/verify_main.py
      python3 checks/verify_cancellation.py
      ;;
    --figures)
      python3 make_figures.py
      ;;
    *)
      printf 'Unknown option: %s\nUsage: bash build.sh [--checks] [--figures]\n' "$option" >&2
      exit 2
      ;;
  esac
done

latex_options=(-interaction=nonstopmode -halt-on-error)
format_path=/var/lib/texmf/web2c/pdftex/pdflatex.fmt
if [[ -f "$format_path" ]]; then
  latex_options=(-fmt="$format_path" "${latex_options[@]}")
fi

pdflatex "${latex_options[@]}" paper.tex > build_pass1.log 2>&1
pdflatex "${latex_options[@]}" paper.tex > build_pass2.log 2>&1
printf 'Built paper.pdf. See build_pass2.log for compiler output.\n'
