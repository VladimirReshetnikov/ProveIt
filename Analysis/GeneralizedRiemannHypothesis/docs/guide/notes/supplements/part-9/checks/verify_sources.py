#!/usr/bin/env python3
"""Verify the audited Git blobs using the Python standard library.

Usage: python3 checks/verify_sources.py path/to/ProveIt
Also accepts the directory containing Lean/grh and docs/guide.
"""
import argparse
import csv
import hashlib
from pathlib import Path


TREES = {
    "Lean/grh": "34f218717a54dd33ade5eba0883cdaff07d60e27",
    "docs/guide": "94f32830bd60df2631614e44bdd59ce2edfc151c",
}


def git_hash(kind, data):
    return hashlib.sha1(kind + b" " + str(len(data)).encode("ascii")
                        + b"\0" + data).digest()


def tree_hash(children):
    # Every listed blob is a regular 100644 entry in these Git trees.
    entries = []
    for name, child in children.items():
        name = name.encode("utf8")
        if isinstance(child, dict):
            mode, key, digest = b"40000", name + b"/", tree_hash(child)
        else:
            mode, key, digest = b"100644", name, child
        entries.append((key, mode + b" " + name + b"\0" + digest))
    return git_hash(b"tree", b"".join(entry for _, entry in sorted(entries)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path)
    args = parser.parse_args()
    root = args.checkout
    if not (root / "Lean/grh").is_dir():
        root = root / "Analysis/GeneralizedRiemannHypothesis"
    manifest = Path(__file__).resolve().parents[1] / "evidence/source-blobs.tsv"
    paths = set()
    mismatches = []
    trees = {name: {} for name in TREES}
    with manifest.open(encoding="utf-8", newline="") as source:
        for row in csv.DictReader(source, delimiter="\t"):
            name = row["path_from_grh_project"]
            filename = Path(name)
            if (filename.is_absolute() or ".." in filename.parts or name in paths
                    or not name.startswith(("Lean/grh/", "docs/guide/"))):
                raise ValueError(f"Unexpected manifest path {name!r}")
            paths.add(name)
            path = root / filename
            if not path.is_file():
                mismatches.append(f"Missing: {name}")
                continue
            content = path.read_bytes()
            digest = git_hash(b"blob", content)
            if digest.hex() != row["git_blob_sha1"]:
                mismatches.append(f"Git blob mismatch: {name}")
            prefix = "/".join(filename.parts[:2])
            branch = trees[prefix]
            for component in filename.parts[2:-1]:
                branch = branch.setdefault(component, {})
            branch[filename.name] = digest
    if len(paths) != 1171:
        raise SystemExit(f"Manifest has {len(paths)} paths; expected 1171.")
    if mismatches:
        raise SystemExit("\n".join(mismatches))
    print(f"Matched all {len(paths)} listed Git blobs against the audited snapshot.")
    for name, expected in TREES.items():
        if tree_hash(trees[name]).hex() != expected:
            raise SystemExit(f"Git tree mismatch: {name}")
        print(f"{name} tree {expected}")
    print("ProveIt commit 1df7b197a34ccc6d42e47bfffd3ddd847afa769f")


if __name__ == "__main__":
    main()
