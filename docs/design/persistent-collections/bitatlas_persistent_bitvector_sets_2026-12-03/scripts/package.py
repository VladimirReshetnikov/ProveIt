#!/usr/bin/env python3
"""Build and verify a source/results/paper archive, excluding local build debris."""
import argparse
import hashlib
from pathlib import Path
import zipfile

root = Path(__file__).resolve().parents[1]
parser = argparse.ArgumentParser()
parser.add_argument("--output", type=Path,
                    default=root.parent / "bitatlas_persistent_bitvector_sets_2026-12-03.zip")
args = parser.parse_args()
output = args.output.resolve()
output.parent.mkdir(parents=True, exist_ok=True)

excluded_parts = {"build", "__pycache__", ".git"}
excluded_suffixes = {".aux", ".log", ".out", ".fls", ".fdb_latexmk", ".pyc", ".zip"}
files = sorted(p for p in root.rglob("*") if p.is_file()
               and not (set(p.relative_to(root).parts) & excluded_parts)
               and p.suffix not in excluded_suffixes
               and p.name != "MANIFEST.sha256")
required = [root / "paper/bitatlas.pdf", root / "paper/bitatlas.tex",
            root / "include/bitatlas.hpp", root / "results/operation_counts.csv"]
for path in required:
    if path not in files:
        raise SystemExit(f"Required deliverable missing: {path}")
manifest = root / "MANIFEST.sha256"
manifest.write_text("".join(
    f"{hashlib.sha256(p.read_bytes()).hexdigest()}  {p.relative_to(root).as_posix()}\n"
    for p in files))
files.append(manifest)
files.sort()
with zipfile.ZipFile(output, "w", zipfile.ZIP_DEFLATED, compresslevel=9) as archive:
    for path in files:
        info = zipfile.ZipInfo("bitatlas/" + path.relative_to(root).as_posix(),
                               date_time=(2026, 12, 3, 0, 0, 0))
        info.compress_type = zipfile.ZIP_DEFLATED
        info.external_attr = 0o100644 << 16
        archive.writestr(info, path.read_bytes())
with zipfile.ZipFile(output) as archive:
    if archive.testzip() is not None:
        raise SystemExit("ZIP integrity verification failed")
    for line in archive.read("bitatlas/MANIFEST.sha256").decode().splitlines():
        digest, name = line.split("  ", 1)
        if hashlib.sha256(archive.read("bitatlas/" + name)).hexdigest() != digest:
            raise SystemExit(f"Manifest mismatch: {name}")
print(f"Verified {len(files)} files in {output.name} ({output.stat().st_size:,} bytes)")
