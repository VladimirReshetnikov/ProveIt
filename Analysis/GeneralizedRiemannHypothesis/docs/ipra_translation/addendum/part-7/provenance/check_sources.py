"""Verify the source snapshot against the Git blob names recorded for this report."""
import argparse
import hashlib
import json
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("checkout", type=Path)
root = parser.parse_args().checkout
manifest = json.loads(Path(__file__).with_name("sources.json").read_text())
for relpath, digest in manifest["git_blobs"].items():
    data = (root / relpath).read_bytes()
    header = f"blob {len(data)}".encode() + bytes([0])
    if hashlib.sha1(header + data).hexdigest() != digest:
        raise SystemExit(f"Git blob mismatch for {relpath}")
print(f'{len(manifest["git_blobs"])} selected Git blobs match {manifest["revision"]}.')
