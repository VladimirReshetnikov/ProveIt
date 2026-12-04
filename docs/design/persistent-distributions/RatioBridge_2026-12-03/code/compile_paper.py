"""Compile the manuscript, including an isolated fallback for unindexed TeX Live.

Normal TeX installations use pdflatex directly. Some minimal environments have
the TeX packages but lack generated format and font-map databases. The fallback
creates those derived files in build/tex without modifying the installation.
"""
from __future__ import annotations
import os
from pathlib import Path
import shutil
import subprocess

ROOT = Path(__file__).resolve().parents[1]


def main():
    if not shutil.which("pdflatex"):
        raise SystemExit("Install pdflatex and the packages listed in README.md")
    env = os.environ.copy()
    log = []

    def lookup(name):
        if not shutil.which("kpsewhich"):
            return ""
        result = subprocess.run(["kpsewhich", name], env=env, capture_output=True, text=True)
        return result.stdout.strip() if result.returncode == 0 else ""

    def run(command, cwd):
        result = subprocess.run(command, cwd=cwd, env=env, capture_output=True, text=True)
        log.append(result.stdout + result.stderr)
        if result.returncode:
            (ROOT / "results/latex_build.txt").write_text("\n".join(log))
            raise RuntimeError("LaTeX compilation failed:\n" + "\n".join(log[-1].splitlines()[-25:]))

    command = ["pdflatex"]
    if not lookup("pdflatex.fmt") or not lookup("article.cls"):
        main_tree = Path("/usr/share/texlive/texmf-dist")
        extra_tree = Path("/usr/share/texmf")
        if not (main_tree / "tex/latex/base/latex.ltx").exists():
            raise SystemExit("The TeX installation lacks its LaTeX format; initialize it or install a complete TeX distribution")
        cache = ROOT / "build/tex"
        cache.mkdir(parents=True, exist_ok=True)
        env["TEXINPUTS"] = f".:{main_tree}/tex//:{extra_tree}/tex//:"
        for variable, subdir in [("TFMFONTS", "tfm"), ("T1FONTS", "type1"),
                                 ("ENCFONTS", "enc"), ("VFFONTS", "vf")]:
            env[variable] = f"{main_tree}/fonts/{subdir}//:{extra_tree}/fonts/{subdir}//:"
        env["TEXFONTMAPS"] = f"{cache}:{main_tree}/fonts/map//:{extra_tree}/fonts/map//:"
        maps = [extra_tree / "fonts/map/dvips/lm/lm.map"]
        maps += [main_tree / "fonts/map/dvips/amsfonts" / name
                 for name in ["cm.map", "cmextra.map", "latxfont.map", "symbols.map"]]
        if not all(path.exists() for path in maps):
            raise SystemExit("Install the Latin Modern and AMS fonts for the TeX fallback")
        (cache / "pdftex.map").write_text("\n".join(path.read_text() for path in maps))
        fmt = cache / "pdflatex.fmt"
        if not fmt.exists():
            run(["pdftex", "-ini", "-etex", "-jobname=pdflatex", "-progname=pdflatex",
                 "-interaction=nonstopmode", "-halt-on-error", "pdflatex.ini"], cache)
        command += ["-fmt=" + str(fmt)]
    command += ["-interaction=nonstopmode", "-halt-on-error", "ratio_bridge.tex"]
    for _ in range(2):
        run(command, ROOT / "paper")
    (ROOT / "results/latex_build.txt").write_text("\n".join(log))
    print("Compiled paper/ratio_bridge.pdf")


if __name__ == "__main__":
    main()
