#!/usr/bin/env python3
"""Download pinned public catalog sources and verify the recorded hashes."""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import urllib.request


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", default="sources", help="Destination directory")
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    destination = Path(args.output).resolve()
    manifest = json.loads((root / "source_manifest.json").read_text())
    for entry in manifest["catalog_files"]:
        relative = Path(entry["repository_path"])
        if relative.is_absolute() or ".." in relative.parts:
            raise SystemExit("Unsafe manifest path")
        url = entry["raw_url"]
        if not url.startswith("https://raw.githubusercontent.com/VladimirReshetnikov/ProveIt/"):
            raise SystemExit("Unexpected download host/path")
        with urllib.request.urlopen(url, timeout=60) as response:
            data = response.read()
        digest = hashlib.sha256(data).hexdigest()
        blob = hashlib.sha1(b"blob " + str(len(data)).encode("ascii") + b"\0" + data).hexdigest()
        if digest != entry["sha256"] or blob != entry["git_blob_sha1"]:
            raise SystemExit(f"Hash mismatch: {relative}")
        path = destination / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
        print(f"Verified {relative}")
    print(f"Verified {len(manifest['catalog_files'])} pinned sources.")


if __name__ == "__main__":
    main()
