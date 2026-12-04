#!/usr/bin/env python3
"""Create a clean deterministic ZIP and a SHA-256 manifest."""
import hashlib
from pathlib import Path
import zipfile

ROOT = Path(__file__).resolve().parents[1]
ARCHIVE = ROOT.parent / "likelihooddag_research_2026-12-03.zip"
SKIP_SUFFIXES = {".aux", ".log", ".out", ".fls", ".fdb_latexmk", ".pyc", ".synctex.gz"}
def include(path):
    return (path.is_file()
            and "__pycache__" not in path.parts
            and not any(path.name.endswith(suffix) for suffix in SKIP_SUFFIXES)
            and path.name != "SHA256SUMS.txt")

paths = sorted(p for p in ROOT.rglob("*") if include(p))
manifest = ROOT / "SHA256SUMS.txt"
manifest.write_text("".join(
    hashlib.sha256(p.read_bytes()).hexdigest() + "  " +
    p.relative_to(ROOT).as_posix() + "\n" for p in paths))
paths.append(manifest)
with zipfile.ZipFile(ARCHIVE, "w", zipfile.ZIP_DEFLATED, compresslevel=9) as archive:
    for path in sorted(paths):
        info = zipfile.ZipInfo(ROOT.name + "/" + path.relative_to(ROOT).as_posix(),
                               date_time=(2026, 12, 3, 12, 0, 0))
        info.compress_type = zipfile.ZIP_DEFLATED
        info.external_attr = 0o644 << 16
        archive.writestr(info, path.read_bytes())
with zipfile.ZipFile(ARCHIVE) as archive:
    assert archive.testzip() is None
    members = set(archive.namelist())
    for essential in ("paper/likelihooddag.tex", "paper/likelihooddag.pdf",
                      "src/likelihooddag.py", "results/verification.json"):
        assert ROOT.name + "/" + essential in members
print("ARCHIVE", ARCHIVE)
print("BYTES", ARCHIVE.stat().st_size)
print("FILES", len(paths))
print("SHA256", hashlib.sha256(ARCHIVE.read_bytes()).hexdigest())

