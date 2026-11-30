#!/usr/bin/env python3
"""Compare the source manifest with Git's pinned tree and verify the bytes and cited lines."""

import argparse
import csv
import hashlib
from pathlib import Path
import re
import subprocess
import sys
from collections import Counter
from contextlib import contextmanager

REVISION = "652f68b2e4333e590876bad2cc22a211264ba23b"
SUBTREE = "Analysis/GeneralizedRiemannHypothesis"
SCOPES = ("Lean/grh", "docs/guide")
MANIFEST = Path(__file__).with_name("source-blobs.tsv")
CITATION = re.compile(r"\\src\s*\{([^{}]+)\}\s*\{([^{}]+)\}")
RANGE = re.compile(r"([0-9]+)(?:-{1,2}(?:L)?([0-9]+))?")


def run_git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args])


def pinned_tree(repo):
    output = run_git(repo, "ls-tree", "-rz", REVISION + ":" + SUBTREE, "--", *SCOPES)
    files = {}
    for entry in output.split(b"\0"):
        if entry:
            metadata, name = entry.split(b"\t", 1)
            mode, kind, oid = metadata.decode("ascii").split()
            if kind != "blob":
                raise ValueError("unexpected non-blob entry " + name.decode())
            files[name.decode("utf-8")] = (mode, oid)
    return files


def read_manifest():
    files = {}
    with MANIFEST.open(encoding="utf-8", newline="") as stream:
        reader = csv.DictReader(stream, delimiter="\t")
        if reader.fieldnames != ["path", "git_mode", "git_blob_sha1"]:
            raise ValueError("manifest header mismatch")
        for row in reader:
            name = row["path"]
            if name in files:
                raise ValueError("duplicate manifest entry " + name)
            files[name] = (row["git_mode"], row["git_blob_sha1"])
    return files


@contextmanager
def git_reader(repo):
    command = ["git", "-C", str(repo), "cat-file", "--batch"]
    with subprocess.Popen(command, stdin=subprocess.PIPE, stdout=subprocess.PIPE) as process:
        def read(oid):
            process.stdin.write(oid.encode("ascii") + b"\n")
            process.stdin.flush()
            header = process.stdout.readline().decode("ascii").strip().split()
            if len(header) != 3 or header[:2] != [oid, "blob"]:
                raise ValueError("Git could not read blob " + oid)
            size = int(header[2])
            data = process.stdout.read(size)
            if len(data) != size or process.stdout.read(1) != b"\n":
                raise ValueError("truncated blob " + oid)
            return data
        try:
            yield read
        finally:
            process.stdin.close()
            process.wait()


def local_path(args, name):
    for part, replacement in (("part-1", args.part_1), ("part-2", args.part_2)):
        prefix = "docs/guide/addendum/" + part + "/"
        if replacement is not None and name.startswith(prefix):
            return replacement / name[len(prefix):]
    return args.base / name


def category(name):
    if name.startswith("Lean/grh/"):
        return "Lean package"
    if name.startswith("docs/guide/addendum/part-1/"):
        return "Guide addendum part 1"
    if name.startswith("docs/guide/addendum/part-2/"):
        return "Guide addendum part 2"
    return "Guide outside addenda"


def validate_bytes(files, read):
    groups = Counter()
    line_counts = {}
    byte_total = 0
    for name, (mode, oid) in files.items():
        if mode not in {"100644", "100755"}:
            raise ValueError("unexpected file mode at " + name)
        data = read(name, oid)
        header = ("blob " + str(len(data)) + "\0").encode("ascii")
        if hashlib.sha1(header + data).hexdigest() != oid:
            raise ValueError("source bytes differ at " + name)
        line_counts[name] = data.count(b"\n") + int(bool(data) and not data.endswith(b"\n"))
        groups[category(name)] += 1
        byte_total += len(data)
    for group in ("Lean package", "Guide outside addenda", "Guide addendum part 1", "Guide addendum part 2"):
        print(f"{group}: {groups[group]} files")
    print(f"Git blob checks: {len(files)} files, {byte_total} bytes, all matched")
    print(f"Lean source files: {sum(name.startswith('Lean/grh/') and name.endswith('.lean') for name in files)}")
    print(f"Guide chapter files: {sum(name.startswith('docs/guide/chapters/') and name.endswith('.tex') for name in files)}")
    return line_counts


def validate_links(inputs, line_counts):
    tex_paths = set()
    for item in inputs:
        if not item.exists():
            raise ValueError("missing TeX input " + str(item))
        tex_paths.update(item.rglob("*.tex") if item.is_dir() else [item])
    links = 0
    distinct = set()
    for tex in sorted(tex_paths):
        content = tex.read_text(encoding="utf-8")
        for match in CITATION.finditer(content):
            name, raw_range = match.groups()
            if name.startswith("#"):
                continue  # TeX macro definition
            if name not in line_counts:
                raise ValueError(f"{tex.name}: source path outside manifest or absent: {name}")
            location = RANGE.fullmatch(raw_range.strip())
            if location is None:
                raise ValueError(f"{tex.name}: invalid line range {raw_range!r} for {name}")
            first, last = int(location[1]), int(location[2] or location[1])
            if not 1 <= first <= last <= line_counts[name]:
                raise ValueError(f"{tex.name}: range {raw_range} outside {name} (length {line_counts[name]})")
            links += 1
            distinct.add((name, first, last))
    print(f"TeX source references: {links} occurrences, {len(distinct)} distinct path/range pairs in {len(tex_paths)} TeX files")
    print("Reference checks establish path and line existence. They do not check the interpretation of the passages.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo", type=Path, help="ProveIt Git checkout containing the pinned revision")
    parser.add_argument("--base", type=Path, help="verify materialized bytes under this GRH directory instead of reading Git blobs")
    parser.add_argument("--part-1", type=Path, help="part-1 directory override when using --base")
    parser.add_argument("--part-2", type=Path, help="part-2 directory override when using --base")
    parser.add_argument("--tex", type=Path, nargs="+", default=[], help="TeX files or directories whose source-reference ranges to check")
    args = parser.parse_args()
    if (args.part_1 or args.part_2) and args.base is None:
        parser.error("addendum directory overrides require --base")
    files = read_manifest()
    expected = pinned_tree(args.repo)
    if files != expected:
        difference = sorted(name for name in files.keys() | expected.keys() if files.get(name) != expected.get(name))
        raise ValueError("pinned tree differs at " + ", ".join(difference[:10]))
    print("Repository: VladimirReshetnikov/ProveIt")
    print("Revision:", REVISION)
    print("Manifest matches both complete pinned subtrees, including paths, modes and blob identifiers.")
    if args.base is None:
        with git_reader(args.repo) as read:
            counts = validate_bytes(files, lambda name, oid: read(oid))
    else:
        counts = validate_bytes(files, lambda name, oid: local_path(args, name).read_bytes())
    if args.tex:
        validate_links(args.tex, counts)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.SubprocessError) as exc:
        sys.exit(str(exc))
