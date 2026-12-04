#!/usr/bin/env python3
"""Package the complete research artifact without caches or TeX build debris."""
from __future__ import annotations
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import zipfile

ROOT = Path(__file__).resolve().parents[1]
SUFFIXES = {".tex", ".pdf", ".md", ".py", ".json", ".csv", ".png"}

def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output-dir", type=Path, default=ROOT.parent / "output")
    args = parser.parse_args()
    out = args.output_dir.resolve()
    out.mkdir(parents=True, exist_ok=True)
    if out == ROOT or ROOT in out.parents:
        parser.error("output directory must be outside the source artifact directory")
    assert (ROOT / "paper.pdf").is_file(), "Build paper.pdf first."
    selected = sorted(
        p for p in ROOT.rglob("*")
        if p.is_file() and p.suffix in SUFFIXES
        and not any(part.startswith(".") or part in {"build", "__pycache__"}
                    for part in p.relative_to(ROOT).parts)
    )
    manifest = ROOT / "MANIFEST.sha256"
    manifest.write_text("".join(
        hashlib.sha256(p.read_bytes()).hexdigest() + "  " +
        p.relative_to(ROOT).as_posix() + "\n" for p in selected
    ))
    selected.append(manifest)
    archive = out / "persistent_renaming_index.zip"
    prefix = "persistent_renaming_index/"
    with zipfile.ZipFile(archive, "w", compression=zipfile.ZIP_DEFLATED,
                         compresslevel=9) as z:
        for p in selected:
            entry = zipfile.ZipInfo(prefix+p.relative_to(ROOT).as_posix(),
                                    date_time=(2026, 12, 3, 12, 0, 0))
            entry.compress_type = zipfile.ZIP_DEFLATED
            entry.external_attr = 0o100644 << 16
            z.writestr(entry, p.read_bytes())
    with zipfile.ZipFile(archive) as z:
        assert z.testzip() is None, "ZIP CRC check failed"
        for line in z.read(prefix+"MANIFEST.sha256").decode().splitlines():
            digest, name = line.split("  ", 1)
            assert hashlib.sha256(z.read(prefix+name)).hexdigest() == digest
        for name in ("paper.tex", "paper.pdf", "sections/algorithms.tex",
                     "sections/evaluation_and_context.tex",
                     "sections/references.tex", "code/parametric_windows.py"):
            assert prefix+name in z.namelist()
    pdf = out / "persistent_renaming_index.pdf"
    shutil.copy2(ROOT / "paper.pdf", pdf)
    print(json.dumps({
        "zip": str(archive), "pdf": str(pdf), "packaged_files": len(selected),
        "zip_bytes": archive.stat().st_size, "pdf_bytes": pdf.stat().st_size,
        "zip_sha256": hashlib.sha256(archive.read_bytes()).hexdigest(),
        "archive_crc_and_manifest": "passed",
    }, indent=2))

if __name__ == "__main__":
    main()

