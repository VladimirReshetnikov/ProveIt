#!/usr/bin/env python3
"""Rebuild the three articles, exact check output, and combined PDF report."""
from __future__ import annotations

import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


DOCUMENTS = [
    ("overview", "Overview: results, dependencies, and limits"),
    ("group_rank", "Paper I: counting and approximation of convolution complexity"),
    ("convex_mixing", "Paper II: convex reachability and local projection depth"),
]


def checked(command: list[str], *, cwd: Path, env=None) -> None:
    result = subprocess.run(command, cwd=cwd, env=env, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode:
        print(result.stdout, file=sys.stderr)
        raise SystemExit(result.returncode)
    if result.stdout.strip():
        print(result.stdout[-3500:])


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-tex", action="store_true",
                        help="Use the bundled fallback for incomplete local TeX indexes/formats")
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    try:
        from pypdf import PdfReader, PdfWriter
    except ImportError as exc:
        raise SystemExit("PDF assembly requires the Python package pypdf.") from exc

    with tempfile.TemporaryDirectory(prefix="asymptotic_complexity_build_") as temp:
        work = Path(temp)
        for stem, _title in DOCUMENTS:
            source = root / (stem + ".tex")
            if args.local_tex:
                env = os.environ.copy()
                env["PROVEIT_TEX_RUNTIME"] = str(work / "tex-runtime")
                checked([sys.executable, str(root / "scripts/build_tex_local.py"),
                         str(source), str(work)], cwd=root, env=env)
            else:
                command = ["pdflatex", "-halt-on-error", "-interaction=nonstopmode",
                           "-file-line-error", "-output-directory=" + str(work), source.name]
                for _ in range(2):
                    checked(command, cwd=root)
            log = (work / (stem + ".log")).read_text(errors="replace")
            if "There were undefined references" in log:
                raise SystemExit(f"Unresolved references in {stem}.")
            if "Missing character:" in log:
                raise SystemExit(f"Missing glyphs in {stem}; inspect the LaTeX log.")
            shutil.copy2(work / (stem + ".pdf"), root / (stem + ".pdf"))

        checked([sys.executable, str(root / "verify_group_rank.py"),
                 "--output", str(root / "group_checks.json")], cwd=root)

        writer = PdfWriter()
        for stem, title in DOCUMENTS:
            reader = PdfReader(root / (stem + ".pdf"))
            writer.append(reader, outline_item=title, import_outline=True)
        writer.add_metadata({
            "/Title": "Two Barriers in Asymptotic Complexity",
            "/Author": "Research prepared with AI assistance",
            "/Subject": "Conditional counting and approximation hardness; exact convex reachability",
            "/Keywords": "asymptotic rank, group convolution, #P, NP-hardness, face search, convex quadratic",
        })
        report = root / "research_report.pdf"
        with report.open("wb") as handle:
            writer.write(handle)
        writer.close()
        print(f"Combined report: {report.name}; {len(PdfReader(report).pages)} pages")


if __name__ == "__main__":
    main()
