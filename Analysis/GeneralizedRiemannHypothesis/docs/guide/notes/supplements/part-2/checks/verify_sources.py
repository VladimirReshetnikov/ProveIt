#!/usr/bin/env python3
"""Check the pinned Git objects, line ranges, and all files of the first addendum."""
import argparse
import csv
import hashlib
import subprocess
from collections import defaultdict
from pathlib import Path

PACKAGE = Path(__file__).resolve().parents[1]
ADDENDUM_PREFIX = "Analysis/GeneralizedRiemannHypothesis/docs/guide/addendum/"


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("proveit", type=Path, help="Git repository for VladimirReshetnikov/ProveIt")
    parser.add_argument("archive", type=Path, help="Git repository for leanprover-community/riemann-hypothesis")
    parser.add_argument("reconstruction", type=Path, help="Git repository for jimjamzola/RH-Alpoge-Reconstruction")
    args = parser.parse_args()
    roots = {
        "VladimirReshetnikov/ProveIt": args.proveit,
        "leanprover-community/riemann-hypothesis": args.archive,
        "jimjamzola/RH-Alpoge-Reconstruction": args.reconstruction,
    }
    references = defaultdict(list)
    with (PACKAGE / "sources.tsv").open(encoding="utf-8") as stream:
        for row in csv.DictReader(stream, delimiter="\t"):
            key = (row["repository"], row["revision"], row["path"], row["git_blob"])
            references[key].append(row)
    expected_addendum = set()
    checked = 0
    for (repository, revision, path, expected), rows in references.items():
        repo = roots[repository]
        actual = git(repo, "rev-parse", revision + ":" + path).decode().strip()
        if actual != expected:
            raise ValueError(f"Git object mismatch for {repository}/{path}")
        data = git(repo, "cat-file", "blob", actual)
        header = b"blob " + str(len(data)).encode() + b"\0"
        if hashlib.sha1(header + data).hexdigest() != expected:
            raise ValueError(f"Content mismatch for {path}")
        for row in rows:
            if row["first_line"]:
                lo, hi = int(row["first_line"]), int(row["last_line"])
                if not 1 <= lo <= hi <= len(data.splitlines()):
                    raise ValueError(f"Line range outside {path}: {lo} to {hi}")
                checked += 1
            if row["role"] == "first addendum baseline":
                expected_addendum.add(path)
                baseline_revision = revision
    actual_addendum = set(git(args.proveit, "ls-tree", "-r", "--name-only",
                              baseline_revision, "--", ADDENDUM_PREFIX).decode().splitlines())
    if expected_addendum != actual_addendum:
        raise ValueError("The inventory does not cover exactly the published addendum.")
    print(f"Matched {len(references)} distinct files at their pinned revisions.")
    print(f"Verified {checked} cited line ranges and all {len(actual_addendum)} published addendum files.")


if __name__ == "__main__":
    main()
