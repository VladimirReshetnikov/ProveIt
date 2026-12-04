"""Two-pass pdflatex build; no shell invocation or network access.

Normally uses the installed TeX setup. If TeX Live has its package files but
no prebuilt format database, bootstraps a private, temporary format and font
map. It never writes to the system TeX installation.
"""
from contextlib import contextmanager
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def kpsewhich(*args):
    if shutil.which("kpsewhich") is None:
        return ""
    run = subprocess.run(["kpsewhich", *args], capture_output=True, text=True)
    return run.stdout.strip() if run.returncode == 0 else ""


@contextmanager
def tex_environment():
    env = os.environ.copy()
    if kpsewhich("pdflatex.fmt") and kpsewhich("pdftex.map"):
        yield env
        return

    tex_root = kpsewhich("-var-value=TEXMFROOT")
    candidates = ([Path(tex_root) / "texmf-dist"] if tex_root else [])
    candidates.extend([Path("/usr/share/texlive/texmf-dist"), Path("/usr/share/texmf")])
    roots = list(dict.fromkeys(p for p in candidates if p.is_dir()))
    if not roots or shutil.which("pdftex") is None:
        # Let the regular build report its own installation-specific diagnostic.
        yield env
        return

    with tempfile.TemporaryDirectory(prefix="gaugechain-tex-") as tmp:
        # Omitting TeX's !! prefixes permits disk lookup without an ls-R database.
        env["TEXMF"] = "{" + ",".join(str(p) for p in roots) + "}"
        env["TEXFORMATS"] = tmp
        env["TEXFONTMAPS"] = tmp
        maps = []
        for root in roots:
            maps.extend(root.glob("fonts/map/dvips/lm/lm.map"))
            maps.extend(sorted(root.glob("fonts/map/dvips/amsfonts/*.map")))
        (Path(tmp) / "pdftex.map").write_text(
            "\n".join(p.read_text() for p in maps), encoding="utf-8")
        run = subprocess.run(
            ["pdftex", "-ini", "-etex", "-jobname=pdflatex", "-progname=pdflatex",
             "-interaction=nonstopmode", "-halt-on-error", "pdflatex.ini"],
            cwd=tmp, env=env, capture_output=True, text=True)
        if run.returncode:
            print(run.stdout[-6000:])
            raise SystemExit("Could not initialize a private pdflatex format.")
        yield env


def main():
    if shutil.which("pdflatex") is None:
        raise SystemExit("pdflatex is required to rebuild the paper.")
    paper = ROOT / "paper"
    with tex_environment() as env:
        for _ in range(2):
            run = subprocess.run(["pdflatex", "-interaction=nonstopmode", "-halt-on-error",
                                  "gauge_chain.tex"], cwd=paper, env=env,
                                 capture_output=True, text=True)
            if run.returncode:
                print(run.stdout[-10000:])
                raise SystemExit("LaTeX build failed.")
    log = (paper / "gauge_chain.log").read_text(errors="replace")
    if re.search(r"undefined references|Citation .* undefined|Reference .* undefined", log):
        raise SystemExit("Unresolved references in paper.")
    if "Overfull \\hbox" in log or "Overfull \\vbox" in log:
        print("Layout warnings require inspection:")
        for line in log.splitlines():
            if "Overfull" in line:
                print(line)
    print(f"Built {paper / 'gauge_chain.pdf'}")


if __name__ == "__main__":
    main()
