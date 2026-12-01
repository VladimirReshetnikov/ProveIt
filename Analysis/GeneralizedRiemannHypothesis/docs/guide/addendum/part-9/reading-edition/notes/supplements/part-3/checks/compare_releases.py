#!/usr/bin/env python3
"""Reconstruct and compare the two src tree hashes using the manifest and upstream delta."""
import argparse
import csv
import hashlib
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
CURRENT = "0f9babca4f2b2176c9fd0c12eb9b4d7481762d3a"
UPSTREAM = "55fe9c6cb2e5be421c5871e772b6d736ecb5d164"
UPSTREAM_COMMIT = "72fead102f663d5c7a407964a13dc0cf9d977207"


def tree_hash(files):
    root = {}
    for path, oid in files.items():
        node = root
        parts = path.split("/")
        for name in parts[:-1]:
            node = node.setdefault(name, {})
        node[parts[-1]] = oid

    def digest(entries):
        encoded = []
        for name, value in entries.items():
            name = name.encode("utf-8")
            if isinstance(value, dict):
                key, mode, oid = name + b"/", b"40000", digest(value)
            else:
                key, mode, oid = name, b"100644", bytes.fromhex(value)
            encoded.append((key, mode + b" " + name + b"\0" + oid))
        content = b"".join(entry for _, entry in sorted(encoded))
        return hashlib.sha1(f"tree {len(content)}\0".encode() + content).digest()

    return digest(root).hex()


def read_table(name):
    with (HERE / name).open(encoding="utf-8", newline="") as stream:
        return list(csv.DictReader(stream, delimiter="\t"))


def main():
    prefix = "Lean/grh/src/"
    current = {row["path"][len(prefix):]: row["git_blob_sha1"]
               for row in read_table("source-blobs.tsv") if row["path"].startswith(prefix)}
    older = current.copy()
    for row in read_table("upstream-source-delta.tsv"):
        name, oid = row["path"], row["upstream_git_blob_sha1"]
        if oid == "-":
            del older[name]
        else:
            older[name] = oid
    if tree_hash(current) != CURRENT or tree_hash(older) != UPSTREAM:
        raise SystemExit("one or both reconstructed Git tree hashes differ")
    print("ProveIt src tree:", CURRENT)
    print("lsernau/grh-lean src tree:", UPSTREAM)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("upstream_repo", nargs="?", type=Path, help="optional lsernau/grh-lean Git checkout")
    parser.add_argument("--guide-table", type=Path, help="verify the edition's notes/upstream-comparison.tsv")
    args = parser.parse_args()
    if args.upstream_repo:
        upstream_actual = subprocess.check_output(
            ["git", "-C", str(args.upstream_repo), "rev-parse", UPSTREAM_COMMIT + ":grh/src"], text=True).strip()
        if upstream_actual != UPSTREAM:
            raise SystemExit("upstream repository tree hash differs")
        print("Upstream repository confirms the reconstructed tree for commit", UPSTREAM_COMMIT)
    if args.guide_table:
        with args.guide_table.open(encoding="utf-8", newline="") as stream:
            rows = list(csv.DictReader(stream, delimiter="\t"))
        if len(rows) != len(current) or {r["path_under_src"] for r in rows} != set(current):
            raise SystemExit("the published comparison table has different paths")
        for row in rows:
            name = row["path_under_src"]
            status = ("absent upstream" if name not in older else
                      "identical" if older[name] == current[name] else "different")
            if row["ProveIt_blob_efa221e9"] != current[name] or row["comparison"] != status:
                raise SystemExit("ProveIt blob or classification differs in table: " + name)
            if row["upstream_blob_72fead10"] != older.get(name, ""):
                raise SystemExit("upstream blob differs in table: " + name)
        print(f"All {len(rows)} hashes and classifications in the published path table agree with the reconstructed trees.")
    same = sum(older[p] == current[p] for p in older.keys() & current.keys())
    print(f"ProveIt: {len(current)} source files. Upstream: {len(older)} source files.")
    print(f"Same path and bytes: {same}")
    print(f"Same path, different blob: {len(older.keys() & current.keys()) - same}")
    for label, paths in (("Only in ProveIt", current.keys() - older.keys()),
                         ("Only in upstream", older.keys() - current.keys())):
        print(f"{label} ({len(paths)}):")
        for path in sorted(paths):
            print("  " + path)
    print("Blob differences include editorial changes. The counts do not measure mathematical changes.")


if __name__ == "__main__":
    main()
