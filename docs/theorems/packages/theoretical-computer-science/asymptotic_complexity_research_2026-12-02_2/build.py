#!/usr/bin/env python3
"""Build all three papers and the combined research report."""
from pathlib import Path
import shutil
import subprocess

ROOT = Path(__file__).resolve().parent
PAPERS = ("serial_memory_space.tex", "tensor_contraction.tex", "smoothness_separation.tex")


def compile_tex(source: Path) -> None:
    if shutil.which("tectonic"):
        command = ["tectonic", "--keep-logs", source.name]
    elif shutil.which("latexmk"):
        command = ["latexmk", "-pdf", "-interaction=nonstopmode", "-halt-on-error", source.name]
    else:
        raise SystemExit("Install Tectonic or a TeX distribution with latexmk, then rerun build.py.")
    print(f"Building {source.relative_to(ROOT)}", flush=True)
    subprocess.run(command, cwd=source.parent, check=True)


def main() -> None:
    for name in PAPERS:
        compile_tex(ROOT / "papers" / name)
    compile_tex(ROOT / "asymptotic_complexity_research.tex")
    print("Built asymptotic_complexity_research.pdf and all individual papers.")


if __name__ == "__main__":
    main()
