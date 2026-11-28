#!/usr/bin/env python3
"""Verify the inspected source pin, hashes, declaration anchors, and census.

Usage: python3 checks/check_sources.py /path/to/ProveIt
This does not run Lean or validate the original mathematical proof.
"""
import hashlib
import json
from pathlib import Path
import subprocess
import sys


def main():
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    root = Path(sys.argv[1]).resolve()
    package = Path(__file__).resolve().parents[1]
    manifest = json.loads((package / "evidence/source_manifest.json").read_text())
    proposal = json.loads((package / "evidence/proposal_prose_manifest.json").read_text())
    head = subprocess.check_output(["git", "-C", str(root), "rev-parse", "HEAD"], text=True).strip()
    assert head == manifest["commit"], ("wrong source revision", head)
    for item in manifest["files"]:
        content = (root / item["path"]).read_bytes()
        assert hashlib.sha256(content).hexdigest() == item["sha256"], item["path"]
        lines = content.decode().splitlines()
        assert len(lines) == item["physical_lines"], item["path"]
        for anchor in item["anchors"]:
            assert anchor["text"] in lines[anchor["line"]-1], anchor
    prefix = "Analysis/GeneralizedRiemannHypothesis/docs/proposals"
    for item in proposal["files"]:
        content = (root / prefix / item["path"]).read_bytes()
        assert len(content) == item["bytes"], item["path"]
        assert hashlib.sha256(content).hexdigest() == item["sha256"], item["path"]
    affected = sum(r["end"]-r["start"]+1 for r in manifest["affected_ranges"])
    assert affected == 565
    leanroot = root / "Analysis/GeneralizedRiemannHypothesis/Lean/grh/src"
    leanfiles = list(leanroot.rglob("*.lean"))
    census = {"lean_files": len(leanfiles),
              "physical_lines": sum(len(p.read_text().splitlines()) for p in leanfiles),
              "bytes": sum(p.stat().st_size for p in leanfiles)}
    assert census == manifest["lean_census"], census
    print(json.dumps({"status": "passed", "commit": head,
                      "source_files_hashed": len(manifest["files"]),
                      "proposal_files_hashed": len(proposal["files"]),
                      "affected_physical_lines": affected, "lean_census": census,
                      "scope": "source identity, anchors and counts; no Lean build"}, indent=2))


if __name__ == "__main__":
    main()
