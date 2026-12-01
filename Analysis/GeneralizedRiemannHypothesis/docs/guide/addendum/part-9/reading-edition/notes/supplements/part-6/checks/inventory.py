#!/usr/bin/env python3
"""Check the archived source inventory against Git and, optionally, extracted source bytes."""
from argparse import ArgumentParser
from hashlib import sha1
from pathlib import Path
from subprocess import check_output

PIN = "30d212aab5bd05fdba328f864339b907886b5841"
JPIN = "c062bca17a28940ea2d203b3c629f784158457ed"
BASE = "Analysis/GeneralizedRiemannHypothesis"
REPORT = Path(__file__).resolve().parents[1]
TREES = {"guide": BASE + "/docs/guide", "grh": BASE + "/Lean/grh"}
NOTES = ["Deep_Powers_at_the_Two_Generators", "Generator_Primes_and_Residual_Minors"]


def git(repo, *args):
    return check_output(["git", "-C", str(repo), *args])


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("repo", type=Path)
    parser.add_argument("--snapshot", type=Path, help="optional directory containing guide/ and grh/")
    parser.add_argument("--justrh-repo", type=Path, help="optional RH-Alpoge-Reconstruction Git checkout")
    parser.add_argument("--write", action="store_true", help="regenerate the provided TSV")
    args = parser.parse_args()
    result = ["tree\tpath\tblob_sha1\tbytes"]
    for name, tree in TREES.items():
        entries = git(args.repo, "ls-tree", "-r", "-l", "-z", PIN, tree).rstrip(b"\0").split(b"\0")
        tree_oid = git(args.repo, "rev-parse", f"{PIN}:{tree}").decode().strip()
        for entry in entries:
            header, raw_path = entry.split(b"\t", 1)
            mode, kind, raw_oid, size = header.split()
            assert kind == b"blob"
            path = raw_path.decode().removeprefix(tree + "/")
            oid = raw_oid.decode()
            size = int(size)
            if args.snapshot is not None:
                data = (args.snapshot / name / path).read_bytes()
                framed = b"blob " + str(len(data)).encode() + b"\0" + data
                if len(data) != size or sha1(framed).hexdigest() != oid:
                    raise ValueError(f"Source bytes differ at {path}")
            result.append(f"{name}\t{path}\t{oid}\t{size}")
        print(f"{name}: {len(entries)} committed blobs, tree {tree_oid}")
    inventory = REPORT / "evidence" / "inventory.tsv"
    text = "\n".join(result) + "\n"
    if args.write:
        inventory.write_text(text, encoding="utf-8")
    elif inventory.read_text(encoding="utf-8") != text:
        raise SystemExit("Inventory differs from commit.")
    if args.justrh_repo:
        for note in NOTES:
            path = f"JustRH/docs/notes/{note}.tex"
            blob = git(args.justrh_repo, "rev-parse", f"{JPIN}:{path}").decode().strip()
            data = (args.justrh_repo / path).read_bytes()
            framed = b"blob " + str(len(data)).encode() + b"\0" + data
            if sha1(framed).hexdigest() != blob:
                raise ValueError(f"Working copy of {path} differs from {JPIN}")
            print(f"{note}: {blob} ({len(data)} bytes)")


if __name__ == "__main__":
    main()
