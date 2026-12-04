#!/usr/bin/env python3
"""Create a deterministic source-and-paper archive; omit executables and caches."""
from __future__ import annotations
import hashlib
import json
from pathlib import Path
import zipfile

ROOT = Path(__file__).resolve().parents[1]
OUTPUT = ROOT.parent / "prefixfold_research.zip"
TOP = {"README.md", "Makefile", "SOURCE_MANIFEST.json", "NOVELTY_AND_LIMITS.md"}
EXTENSIONS = {
    "cpp": {".hpp", ".cpp", ".md", ".txt", ".csv"},
    "python": {".py"},
    "review": {".md", ".py", ".json"},
    "results": {".csv", ".pdf", ".png", ".tex", ".json"},
    "scripts": {".py", ".sh"},
    "paper": {".tex", ".pdf"},
}
files = []
for path in sorted(ROOT.rglob("*")):
    if not path.is_file() or "__pycache__" in path.parts:
        continue
    rel = path.relative_to(ROOT)
    if len(rel.parts) == 1:
        keep = rel.name in TOP
    else:
        family = rel.parts[0]
        keep = path.suffix in EXTENSIONS.get(family, set())
        if family == "cpp" and path.name == "Makefile":
            keep = True
        if family == "paper":
            keep = rel.name in {"prefixfold.tex", "prefixfold.pdf"}
    if keep:
        files.append(path)
required = [ROOT/"paper"/"prefixfold.pdf", ROOT/"paper"/"prefixfold.tex",
            ROOT/"cpp"/"prefixfold.hpp", ROOT/"results"/"validation_summary.json"]
for path in required:
    if path not in files or not path.stat().st_size:
        raise RuntimeError(f"Missing required deliverable {path.name}")
if not (ROOT/"paper"/"prefixfold.pdf").read_bytes().startswith(b"%PDF-"):
    raise RuntimeError("Paper is not a PDF")
checksums = "".join(f"{hashlib.sha256(path.read_bytes()).hexdigest()}  {path.relative_to(ROOT).as_posix()}\n"
                    for path in files)
checksum_path = ROOT / "SHA256SUMS"
checksum_path.write_text(checksums)
files.append(checksum_path)
with zipfile.ZipFile(OUTPUT, "w", zipfile.ZIP_DEFLATED, compresslevel=9) as archive:
    for path in sorted(files):
        info = zipfile.ZipInfo("prefixfold_research/" + path.relative_to(ROOT).as_posix(),
                               date_time=(2026, 12, 3, 12, 0, 0))
        info.compress_type = zipfile.ZIP_DEFLATED
        executable = path.suffix == ".sh"
        info.external_attr = (0o100755 if executable else 0o100644) << 16
        archive.writestr(info, path.read_bytes())
with zipfile.ZipFile(OUTPUT) as archive:
    if archive.testzip() is not None:
        raise RuntimeError("Archive CRC verification failed")
    for entry in checksums.splitlines():
        digest, rel = entry.split("  ", 1)
        if hashlib.sha256(archive.read("prefixfold_research/" + rel)).hexdigest() != digest:
            raise RuntimeError("Archive content digest mismatch")
print(json.dumps({"archive":str(OUTPUT), "files":len(files),
                  "bytes":OUTPUT.stat().st_size,
                  "sha256":hashlib.sha256(OUTPUT.read_bytes()).hexdigest()}, indent=2))

