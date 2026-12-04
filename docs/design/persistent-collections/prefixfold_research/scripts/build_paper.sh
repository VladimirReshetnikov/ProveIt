#!/usr/bin/env bash
set -euo pipefail

# Build the actual LaTeX source, from the artifact root so generated input
# fragments and figures resolve consistently. No network is used by default.
prefixfold_root="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
cd -- "$prefixfold_root"
mkdir -p paper

if command -v kpsewhich >/dev/null 2>&1 && command -v latexmk >/dev/null 2>&1 \
   && [[ -n "$(kpsewhich pdflatex.fmt 2>/dev/null || true)" ]]; then
    exec latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=paper paper/prefixfold.tex
fi

if ! command -v tectonic >/dev/null 2>&1; then
    echo "A working LaTeX installation (latexmk/pdflatex) or Tectonic is required." >&2
    exit 1
fi

prefixfold_tex_args=(--keep-logs --keep-intermediates -Z search-path=. -o paper)
if [[ "${PREFIXFOLD_TEX_ONLINE:-0}" != 1 ]]; then
    prefixfold_tex_args+=(--only-cached)
fi

# Some minimal environments have local Latin Modern metrics but incomplete
# Tectonic caches. These optional local paths avoid downloading those fonts.
for prefixfold_font_dir in \
    /usr/share/texmf/fonts/tfm/public/lm \
    /usr/share/texmf/fonts/type1/public/lm; do
    if [[ -d "$prefixfold_font_dir" ]]; then
        prefixfold_tex_args+=(-Z "search-path=$prefixfold_font_dir")
    fi
done

exec tectonic "${prefixfold_tex_args[@]}" paper/prefixfold.tex
