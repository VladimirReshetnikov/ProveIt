#!/usr/bin/env python3
"""Build the self-contained research ZIP and verify its CRCs and manifest.

Run only after the paper and evidence have been generated. Transient LaTeX
files and Python bytecode are excluded. The archive uses one top-level
SpliceTrace directory and normalized timestamps for reproducible packaging.
"""
from __future__ import annotations
import hashlib
from pathlib import Path
import zipfile

ROOT=Path(__file__).resolve().parents[1]
DEST=ROOT.parent/"SpliceTrace_research.zip"
EXCLUDED={".aux",".log",".out",".toc",".pyc",".synctex.gz"}

def deliverable(path):
    return (path.is_file() and "__pycache__" not in path.parts
            and path.suffix not in EXCLUDED
            and path.name != "MANIFEST.sha256"
            and not path.name.startswith("."))

def main():
    pdf=ROOT/"paper"/"splicetrace.pdf"
    assert pdf.read_bytes().startswith(b"%PDF-"), "Compiled PDF missing"
    assert (ROOT/"paper"/"splicetrace.tex").is_file()
    assert "\nOK\n" in (ROOT/"results"/"validation.txt").read_text()
    files=sorted(p for p in ROOT.rglob("*") if deliverable(p))
    manifest=ROOT/"MANIFEST.sha256"
    manifest.write_text("".join(hashlib.sha256(p.read_bytes()).hexdigest()+
                                "  "+p.relative_to(ROOT).as_posix()+"\n" for p in files))
    files.append(manifest)
    with zipfile.ZipFile(DEST,"w",compression=zipfile.ZIP_DEFLATED,compresslevel=9) as archive:
        for path in sorted(files):
            name="SpliceTrace/"+path.relative_to(ROOT).as_posix()
            info=zipfile.ZipInfo(name,date_time=(2026,12,3,12,0,0))
            info.compress_type=zipfile.ZIP_DEFLATED
            info.external_attr=0o100644 << 16
            archive.writestr(info,path.read_bytes(),compresslevel=9)
    with zipfile.ZipFile(DEST) as archive:
        assert archive.testzip() is None
        for line in archive.read("SpliceTrace/MANIFEST.sha256").decode().splitlines():
            expected,name=line.split("  ",1)
            assert hashlib.sha256(archive.read("SpliceTrace/"+name)).hexdigest()==expected
    print(f"Archive verified: {DEST.name}; {len(files)} files; {DEST.stat().st_size:,} bytes")
    print("Archive SHA256: "+hashlib.sha256(DEST.read_bytes()).hexdigest())

if __name__=="__main__":
    main()
