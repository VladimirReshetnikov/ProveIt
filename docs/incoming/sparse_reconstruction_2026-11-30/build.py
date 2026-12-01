#!/usr/bin/env python3
"""Build the paper with pdfLaTeX and BibTeX. Standard library only."""
from pathlib import Path
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent


def main():
    tex = shutil.which("pdflatex")
    bib = shutil.which("bibtex")
    if not tex or not bib:
        raise SystemExit("Install pdfLaTeX and BibTeX (for example, TeX Live).")
    command = [tex]
    # Prefer normal format discovery; accommodate a minimal Linux installation.
    kpse = shutil.which("kpsewhich")
    found = subprocess.run([kpse, "-progname=pdflatex", "pdflatex.fmt"],
                           capture_output=True, text=True).stdout.strip() if kpse else ""
    fallback = Path("/var/lib/texmf/web2c/pdftex/pdflatex.fmt")
    if not found and fallback.is_file():
        command.append("-fmt=" + str(fallback))
    command += ["-interaction=nonstopmode", "-halt-on-error", "paper.tex"]
    with (ROOT / "build.log").open("w") as log:
        for args in [command, [bib, "paper"], command, command]:
            result = subprocess.run(args, cwd=ROOT, capture_output=True, text=True)
            log.write("$ " + " ".join(args) + "\n" + result.stdout + result.stderr + "\n")
            if result.returncode:
                print((result.stdout + result.stderr)[-7000:], file=sys.stderr)
                raise SystemExit("Build failed; see build.log.")
    final_log = (ROOT / "paper.log").read_text(errors="replace")
    bad = ["undefined references", "undefined citations", "Overfull"]
    if any(marker in final_log for marker in bad):
        raise SystemExit("Build needs review; see paper.log.")
    print("Built " + str(ROOT / "paper.pdf"))


if __name__ == "__main__":
    main()
