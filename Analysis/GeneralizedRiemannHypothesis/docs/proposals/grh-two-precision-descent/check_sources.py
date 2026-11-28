#!/usr/bin/env python3
"""Validate the main report's source anchors and the reviewed proposal tree."""
import argparse
import csv
import hashlib
import subprocess
from pathlib import Path


def rows(path):
    with path.open(encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f, delimiter="\t"))


def blob_hash(content):
    header = b"blob " + str(len(content)).encode("ascii") + b"\0"
    return hashlib.sha1(header + content).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path, help="ProveIt git checkout with the pinned revision")
    checkout = parser.parse_args().checkout
    here = Path(__file__).resolve().parent
    pin = "6e1b236f34f7840c014fac93343746acfa69223b"
    prefix = "Analysis/GeneralizedRiemannHypothesis/"

    def git(*args):
        return subprocess.check_output(["git", "-C", str(checkout), *args])

    objects = {}
    anchors = rows(here / "source-anchors.tsv")
    for row in anchors:
        path = row["source_relative_path"]
        if path not in objects:
            content = git("show", pin + ":" + prefix + "Lean/grh/src/" + path)
            objects[path] = blob_hash(content), content.decode().splitlines()
        digest, lines = objects[path]
        if digest != row["git_blob"] or row["source_fragment"] not in lines[int(row["line"]) - 1]:
            raise ValueError("Mismatched source anchor " + path + " at line " + row["line"])

    proposals = rows(here / "prior-proposals.tsv")
    actual = {}
    for line in git("ls-tree", pin + ":" + prefix + "docs/proposals").decode().splitlines():
        descriptor, name = line.split("\t", 1)
        _, kind, digest = descriptor.split()
        if kind == "tree":
            actual[name] = digest
    expected = {r["proposal_directory"]: r["git_tree_sha"] for r in proposals}
    if actual != expected:
        raise ValueError("Proposal inventory mismatch")
    print(f"{len(anchors)} declaration/use anchors in {len(objects)} files and "
          f"{len(expected)} proposal trees matched {pin}.")


if __name__ == "__main__":
    main()
