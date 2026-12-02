#!/usr/bin/env bash
# Build with installed TeX sources and fonts only. No download is performed.
set -euo pipefail

package_root="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
tex_runtime="$package_root/.texruntime"
mkdir -p "$tex_runtime"

for program in pdftex pdflatex kpsewhich; do
    command -v "$program" >/dev/null || {
        printf 'Required installed program not found: %s\n' "$program" >&2
        exit 1
    }
done

if [[ ! -s "$tex_runtime/pdflatex.fmt" ]]; then
    (
        cd "$tex_runtime"
        pdftex -ini -etex -no-shell-escape -jobname=pdflatex \
            -progname=pdflatex -interaction=nonstopmode -halt-on-error \
            pdflatex.ini
    ) > "$tex_runtime/format_build.log" 2>&1 || {
        cat "$tex_runtime/format_build.log" >&2
        exit 1
    }
fi

# The minimal container has the original map fragments but no generated
# pdftex.map. These cover Latin Modern, Computer Modern, and AMS symbols.
: > "$tex_runtime/pdftex.map"
for font_map in lm.map cm.map cmextra.map symbols.map; do
    map_path="$(kpsewhich "$font_map")"
    if [[ -z "$map_path" || ! -r "$map_path" ]]; then
        printf 'Required installed font map not found: %s\n' "$font_map" >&2
        exit 1
    fi
    cat "$map_path" >> "$tex_runtime/pdftex.map"
    printf '\n' >> "$tex_runtime/pdftex.map"
done

if [[ "${1:-}" == "--setup-only" ]]; then
    printf 'Offline TeX runtime prepared: %s\n' "$tex_runtime"
    exit 0
fi

cd "$package_root"
for pass in 1 2 3; do
    TEXFORMATS="$tex_runtime:" TEXFONTMAPS="$tex_runtime:" \
        pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error \
        critical_stick_intersections.tex \
        > "$tex_runtime/manuscript_pass_${pass}.log" 2>&1 || {
            cat "$tex_runtime/manuscript_pass_${pass}.log" >&2
            exit 1
        }
done
printf 'Built %s/critical_stick_intersections.pdf\n' "$package_root"
