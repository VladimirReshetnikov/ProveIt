#!/usr/bin/env python3
"""Check the research snapshot and proposal inventory against a ProveIt clone."""
import json
import subprocess
import sys
from pathlib import Path

evidence = Path(__file__).resolve().parents[1] / "evidence"
pin = json.loads((evidence / "source_pin.json").read_text())
catalog = json.loads((evidence / "proposal_comparison.json").read_text())
revision = pin["revision"]
repo = sys.argv[1]


def object_id(path):
    return subprocess.check_output(
        ["git", "-C", repo, "rev-parse", f"{revision}:{path}"], text=True
    ).strip()


def require_equal(label, observed, expected):
    if observed != expected:
        raise SystemExit(f"{label}: expected {expected!r}, found {observed!r}")


for entry in pin["checked_files"]:
    require_equal(entry["path"], object_id(pin["subdirectory"] + entry["path"]), entry["blob"])

base = catalog["base"]
packages = catalog["packages"]
actual = subprocess.check_output(
    ["git", "-C", repo, "ls-tree", "--name-only", f"{revision}:{base}"], text=True
).splitlines()
require_equal("proposal folders", sorted(actual), sorted(item["name"] for item in packages))
texts = 0
for item in packages:
    folder = f"{base}/{item['name']}"
    require_equal(folder, object_id(folder), item["tree"])
    for entry in item["reviewed_texts"]:
        path = f"{folder}/{entry['path']}"
        require_equal(path, object_id(path), entry["git_blob"])
        texts += 1
print(f"Verified {len(pin['checked_files'])} source blobs, {len(packages)} proposal trees and {texts} proposal texts at {revision}.")
