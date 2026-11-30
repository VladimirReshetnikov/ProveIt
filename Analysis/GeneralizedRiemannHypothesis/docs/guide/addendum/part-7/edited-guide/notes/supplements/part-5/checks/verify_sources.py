"""Check the pinned source inventories and manuscript links against a local checkout."""
import argparse
import csv
import hashlib
import re
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parents[1]
PIN = "cfeb59b7999a65c5467b8a617e92926099450e88"
PREFIX = "Analysis/GeneralizedRiemannHypothesis/"
BASE = "https://github.com/VladimirReshetnikov/ProveIt/blob/" + PIN + "/" + PREFIX
SOURCE = {"guide": "docs/guide", "lean": "Lean/grh"}
TREE = {"guide": "8401cb505730027f98232463ca29acbbb1e9822d",
        "lean": "34f218717a54dd33ade5eba0883cdaff07d60e27"}
MACRO = re.compile(r"\\(aclean|acguide|spLean|spGuide|lean|guide)\{([^}]+)\}\{(\d+)\}\{(\d+)\}")
DIRECT = re.compile(re.escape(BASE) + r"(docs/guide|Lean/grh)/([^}#]+?)\\#L(\d+)-L(\d+)\}")


def verify_inventory(kind, root, git):
    manifest = HERE / "evidence" / (kind + "-blobs.tsv")
    entries = {}
    for sha, size, name in csv.reader(manifest.open(encoding="utf-8"), delimiter="\t"):
        data = (root / name).read_bytes()
        digest = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
        if len(data) != int(size) or digest != sha or name in entries:
            raise ValueError("source mismatch " + kind + "/" + name)
        entries[name] = sha
    if git:
        spec = PIN + ":" + PREFIX + SOURCE[kind]
        tree = subprocess.check_output(["git", "-C", git, "rev-parse", spec], text=True).strip()
        if tree != TREE[kind]:
            raise ValueError("unexpected Git tree " + tree)
        data = subprocess.check_output(["git", "-C", git, "ls-tree", "-r", "-z", spec])
        actual = {}
        for record in data.split(b"\0"):
            if record:
                meta, name = record.split(b"\t", 1)
                actual[name.decode()] = meta.split()[2].decode()
        if entries != actual:
            raise ValueError("manifest differs from pinned Git paths or hashes")
    print(f"{kind}: {len(entries)} blob identities and byte counts matched.")
    return entries


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("guide", type=Path, help="the docs/guide directory")
    parser.add_argument("lean", type=Path, help="the Lean/grh directory")
    parser.add_argument("--git", type=Path, help="also compare committed trees in a ProveIt clone")
    parser.add_argument("--write-index", action="store_true", help="regenerate evidence/source-locations.tsv")
    args = parser.parse_args()
    roots = {"guide": args.guide, "lean": args.lean}
    entries = {k: verify_inventory(k, p, args.git) for k,p in roots.items()}
    records = []
    for tex in [HERE / "report.tex", *sorted((HERE / "sections").glob("*.tex"))]:
        for lineno, line in enumerate(tex.read_text().splitlines(), 1):
            matches = []
            for m in MACRO.finditer(line):
                cmd, path, start, end = m.groups()
                lean = cmd.lower().endswith("lean")
                matches.append(("lean" if lean else "guide", ("src/"+path+".lean") if lean else path+".tex", start, end))
            for m in DIRECT.finditer(line):
                subtree, path, start, end = m.groups()
                matches.append(("lean" if subtree == "Lean/grh" else "guide", path, start, end))
            for kind, path, start, end in matches:
                target = roots[kind] / path
                size = len(target.read_text().splitlines())
                if not 1 <= int(start) <= int(end) <= size:
                    raise ValueError(f"{tex.name}:{lineno} links to {path}:{start}-{end}, length {size}")
                records.append([str(tex.relative_to(HERE)), str(lineno), kind, path, start, end,
                                entries[kind][path], BASE + SOURCE[kind] + "/" + path + "#L" + start + "-L" + end])
    header = ["manuscript_file","manuscript_line","subtree","source_file","start","end","git_blob","permalink"]
    index = HERE / "evidence" / "source-locations.tsv"
    contents = [header, *records]
    if args.write_index:
        with index.open("w", newline="", encoding="utf-8") as output:
            csv.writer(output, delimiter="\t", lineterminator="\n").writerows(contents)
    else:
        with index.open(encoding="utf-8") as src:
            if list(csv.reader(src, delimiter="\t")) != contents:
                raise ValueError("source-location index differs from the manuscript")
    print(f"{len(records)} manuscript permalinks have valid source files and line extents.")
    distinct = {(row[2], row[3]) for row in records}
    print(f"Manuscript links cover {len(distinct)} distinct source files.")


if __name__ == "__main__":
    main()
