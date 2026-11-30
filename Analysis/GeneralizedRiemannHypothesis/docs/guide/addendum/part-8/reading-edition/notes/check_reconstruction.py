#!/usr/bin/env python3
"""Verify the text anchors for the source of the J chapters. Pass a JustRH directory."""
import argparse
import csv
import hashlib
from pathlib import Path

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("justrh", type=Path)
    args = parser.parse_args()
    manifest = Path(__file__).with_name("reconstruction-map.tsv")
    cache = {}
    anchors = set()
    with manifest.open(encoding="utf-8", newline="") as stream:
        for row in csv.DictReader(stream, delimiter="\t"):
            relative = row["source_file"]
            if relative not in cache:
                content = (args.justrh / relative).read_bytes()
                digest = hashlib.sha1(b"blob " + str(len(content)).encode() + b"\0" + content).hexdigest()
                cache[relative] = digest, content.decode().splitlines()
            digest, lines = cache[relative]
            line = int(row["line"])
            if digest != row["git_blob"] or row["tex_anchor"] not in lines[line - 1]:
                raise SystemExit(f"Source mismatch at {relative}:{line}")
            if row["url"].rsplit("#L", 1)[-1] != str(line):
                raise SystemExit(f"Link mismatch at {relative}:{line}")
            anchors.add((relative, row["tex_anchor"]))
    print(f"Matched {len(anchors)} TeX anchors in {len(cache)} source files.")
if __name__ == "__main__":
    main()
