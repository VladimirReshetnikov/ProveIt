"""Rebuild the two papers and rerun the exact mathematical checks.

Requires Python 3.10+, SymPy 1.14.0, and a working pdfLaTeX installation.
Run `python3 build.py --checks-only` to skip PDF compilation.
Run `python3 build.py --pdf-only` to compile without rerunning checks.
"""
import argparse
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent


def run(command, cwd=ROOT):
    result = subprocess.run(command, cwd=cwd, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode:
        print(result.stdout[-10000:])
        raise SystemExit(result.returncode)
    return result.stdout


def checks():
    for script, output in (
        ("verify_return_probabilities.py", "return_probabilities.json"),
        ("verify_quadratic_paths.py", "quadratic_paths.json"),
        ("check_path_certificates.py", "path_certificates.json"),
    ):
        run([sys.executable, str(ROOT / "code" / script), "--output",
             str(ROOT / "checks" / output)])
        print(f"PASS: {script}")
    result = json.loads((ROOT / "checks/path_certificates.json").read_text())
    print("Certified segments:", sum(r["segments"] for r in result["results"]))


def pdfs():
    executable = shutil.which("pdflatex")
    if executable is None:
        raise SystemExit("Install a working TeX Live or MiKTeX with pdfLaTeX first.")
    for name in ("return_probabilities", "quadratic_paths"):
        with tempfile.TemporaryDirectory(prefix="proveit_pdf_") as directory:
            for _ in range(2):
                run([executable, "-no-shell-escape", "-interaction=nonstopmode",
                     "-halt-on-error", f"-output-directory={directory}",
                     str(ROOT / "papers" / f"{name}.tex")])
            log = (Path(directory) / f"{name}.log").read_text(errors="replace")
            bad = [line for line in log.splitlines()
                   if "Overfull" in line or "undefined" in line]
            if bad:
                raise SystemExit("LaTeX layout/reference check failed:\n" + "\n".join(bad))
            shutil.copy2(Path(directory) / f"{name}.pdf", ROOT / "papers" / f"{name}.pdf")
        print(f"BUILT: papers/{name}.pdf")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--checks-only", action="store_true")
    group.add_argument("--pdf-only", action="store_true")
    args = parser.parse_args()
    if not args.pdf_only:
        checks()
    if not args.checks_only:
        pdfs()


if __name__ == "__main__":
    main()
