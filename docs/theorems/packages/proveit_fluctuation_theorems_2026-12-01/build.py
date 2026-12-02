#!/usr/bin/env python3
"""Build the three LaTeX documents and merge the report, without network access."""
from pathlib import Path
import os
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent


def capture(args, env=None):
    p = subprocess.run(args, text=True, stdout=subprocess.PIPE,
                       stderr=subprocess.DEVNULL, env=env)
    return p.stdout.strip() if p.returncode == 0 else ""


def latex_setup():
    if not shutil.which("pdflatex"):
        raise SystemExit("pdflatex is required. Install a TeX distribution with the packages used in the sources.")
    env = os.environ.copy()
    options = []
    if capture(["kpsewhich", "pdflatex.fmt"], env):
        return env, options
    # Some containers have a complete TeX tree but no generated format or ls-R.
    # Use filesystem search and generate only local, disposable build support.
    support = ROOT / ".build_support"
    support.mkdir(exist_ok=True)
    roots = []
    for name in ("TEXMFDIST", "TEXMFMAIN", "TEXMFLOCAL"):
        value = capture(["kpsewhich", "--var-value="+name], env)
        if value and Path(value).is_dir() and value not in roots:
            roots.append(value)
    for value in ("/usr/share/texmf", "/etc/texmf"):
        if Path(value).is_dir() and value not in roots:
            roots.append(value)
    if not roots:
        raise SystemExit("No TeX source tree or pdflatex format was found.")
    env["TEXMF"] = "{" + ",".join(roots) + "}"
    fmt = support / "pdflatex.fmt"
    if not fmt.exists():
        p = subprocess.run(["pdftex", "-ini", "-interaction=nonstopmode",
                            "-halt-on-error", "-jobname=pdflatex", "-progname=pdflatex",
                            "-etex", "pdflatex.ini"],
                           cwd=support, env=env, text=True,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        (support/"format_build.log").write_text(p.stdout)
        if p.returncode:
            raise SystemExit("Format build failed; see .build_support/format_build.log")
    maps = []
    for root in roots:
        for name in ("lm.map", "cm.map", "cmextra.map", "symbols.map", "euler.map", "latxfont.map"):
            candidates = sorted(Path(root).glob("fonts/map/dvips/**/"+name))
            if candidates and candidates[0] not in maps:
                maps.append(candidates[0])
    if maps:
        (support/"pdftex.map").write_text("\n".join(p.read_text() for p in maps))
        env["TEXFONTMAPS"] = str(support) + os.pathsep
    options = ["-fmt="+str(fmt)]
    return env, options


def main():
    env, options = latex_setup()
    files = ["overview.tex", "papers/critical_collision_laws.tex",
             "papers/arithmetic_rank_flags.tex"]
    for relative in files:
        source = ROOT / relative
        for _ in range(2):
            p = subprocess.run(["pdflatex", *options, "-interaction=nonstopmode",
                                "-halt-on-error", source.name], cwd=source.parent,
                               env=env, text=True, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT)
            if p.returncode:
                print(p.stdout[-6000:])
                raise SystemExit("LaTeX compilation failed for "+relative)
        print("Compiled", relative)
    try:
        from pypdf import PdfWriter
    except ImportError:
        raise SystemExit("Install pypdf to merge the compiled PDFs.")
    writer = PdfWriter()
    for relative, title in [
        ("overview.pdf", "Overview"),
        ("papers/critical_collision_laws.pdf", "Critical collision laws"),
        ("papers/arithmetic_rank_flags.pdf", "Arithmetic rank flags"),
    ]:
        writer.append(str(ROOT/relative), outline_item=title, import_outline=True)
    writer.add_metadata({"/Title": "Two fluctuation theorems from the ProveIt collection",
                         "/Author": "Research report prepared for Vladimir Reshetnikov"})
    with (ROOT/"research_report.pdf").open("wb") as stream:
        writer.write(stream)
    print("Merged research_report.pdf")


if __name__ == "__main__":
    main()
