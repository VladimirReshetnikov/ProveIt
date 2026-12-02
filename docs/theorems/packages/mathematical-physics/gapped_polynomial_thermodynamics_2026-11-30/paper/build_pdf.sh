#!/usr/bin/env bash
# Build without network access. A local format/font-map fallback supports
# installations whose TeX source files exist but generated databases do not.
set -euo pipefail

paper_dir="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
tex_source="noncomputable_equilibrium.tex"

for executable in pdflatex pdftex kpsewhich; do
    command -v "$executable" >/dev/null || {
        printf 'Required executable is unavailable: %s\n' "$executable" >&2
        exit 1
    }
done

tex_work="${TEXBUILD_WORK:-$(mktemp -d "${TMPDIR:-/tmp}/noncomputable-equilibrium-tex.XXXXXX")}"
mkdir -p "$tex_work"

if [[ -z "$(kpsewhich pdflatex.fmt || true)" ||
      -z "$(kpsewhich latex.ltx || true)" ||
      -z "$(kpsewhich pdftex.map || true)" ]]; then
    tex_dist="${TEX_DIST_ROOT:-/usr/share/texlive/texmf-dist}"
    tex_extra="${TEX_EXTRA_ROOT:-/usr/share/texmf}"
    if [[ ! -f "$tex_dist/tex/latex/base/latex.ltx" ]]; then
        printf 'TeX source tree not found; set TEX_DIST_ROOT to its location.\n' >&2
        exit 1
    fi
    mkdir -p "$tex_work/tex/generic/config" "$tex_work/web2c/pdftex" "$tex_work/fonts/map/pdftex"
    # No !! path prefixes: kpathsea searches installed files directly even
    # when the pre-generated ls-R databases are absent.
    export TEXMF="{$tex_work,$tex_extra,$tex_dist}"
    export TEXFORMATS="$tex_work/web2c/pdftex"
    cat > "$tex_work/tex/generic/config/language.dat" <<'LANGUAGES'
english hyphen.tex
=usenglish
=american
LANGUAGES
    font_maps=(
        "$tex_extra/fonts/map/dvips/lm/lm.map"
        "$tex_dist/fonts/map/dvips/amsfonts/cm.map"
        "$tex_dist/fonts/map/dvips/amsfonts/cmextra.map"
        "$tex_dist/fonts/map/dvips/amsfonts/latxfont.map"
        "$tex_dist/fonts/map/dvips/amsfonts/symbols.map"
    )
    : > "$tex_work/fonts/map/pdftex/pdftex.map"
    for font_map in "${font_maps[@]}"; do
        if [[ ! -f "$font_map" ]]; then
            printf 'Required installed font map is missing: %s\n' "$font_map" >&2
            exit 1
        fi
        cat "$font_map" >> "$tex_work/fonts/map/pdftex/pdftex.map"
        printf '\n' >> "$tex_work/fonts/map/pdftex/pdftex.map"
    done
    (
        cd "$tex_work/web2c/pdftex"
        pdftex -ini -etex -jobname=pdflatex -progname=pdflatex \
            -interaction=nonstopmode -halt-on-error pdflatex.ini
    ) > "$tex_work/format-build.log"
fi

cd "$paper_dir"
for pass_number in 1 2 3; do
    pdflatex -interaction=nonstopmode -halt-on-error "$tex_source" \
        > "$tex_work/paper-pass-${pass_number}.log"
done

printf 'PDF: %s/noncomputable_equilibrium.pdf\n' "$paper_dir"
printf 'Build logs: %s\n' "$tex_work"
