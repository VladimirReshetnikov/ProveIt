#!/usr/bin/env python3
"""Verify the report's pinned ProveIt line citations; uses Python 3 and Git.

From the unpacked report, run:
    python3 checks/sources.py --repo /path/to/ProveIt
The command reads immutable Git objects. For an already materialized source
tree, add --snapshot SNAPSHOT, containing guide/ and grh/. Every local blob is
compared with the pinned Git tree before its line range is used. --write
regenerates evidence/anchors.tsv from the current report. File identity and
range identity are checked here; mathematical interpretation requires reading
the sources. External publications and links without line ranges are excluded.
"""
import argparse
import csv
import hashlib
import io
from pathlib import Path
import re
import subprocess

PIN = "30d212aab5bd05fdba328f864339b907886b5841"
BASE = "Analysis/GeneralizedRiemannHypothesis/"
GUIDE = BASE + "docs/guide/"
LEAN = BASE + "Lean/grh/src/"
REPORT = Path(__file__).resolve().parents[1]
HEADERS = ("report_file", "report_line", "source_path", "first", "last",
           "git_blob", "range_sha256", "first_nonblank_excerpt")
MACROS = {
    "geoGuide": (GUIDE, ".tex"), "sptext": (GUIDE, ".tex"),
    "geoLean": (LEAN, ".lean"), "spcode": (LEAN, ".lean"),
    "gref": (GUIDE + "chapters/", ".tex"),
}
NUMBER = r"[0-9]+(?:\s*(?:--|–|-)\s*[0-9]+)?"
SPELLED = re.compile(
    r"\\nolinkurl\{([^{}]+\.(?:tex|lean))\},\s*lines?\s+("
    + NUMBER + r"(?:\s*(?:,\s*(?:and\s+)?|and\s+)" + NUMBER + r")*)"
)
STRUCTURED = re.compile(
    r"\\(" + "|".join(map(re.escape, MACROS)) +
    r")\{([^{}]+)\}\{([0-9]+)\}\{([0-9]+)\}"
)


DIRECT = re.compile(
    r"\\href\{https://github\.com/VladimirReshetnikov/ProveIt/blob/"
    + PIN + r"/([^{}#]+?)\\?#L([0-9]+)(?:-L([0-9]+))?\}"
)


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args])


def cited_ranges(report, paths):
    body = report.read_text(encoding="utf-8")
    matches = []
    for m in STRUCTURED.finditer(body):
        macro, file, first, last = m.groups()
        pre, suffix = MACROS[macro]
        matches.append((m.start(), pre + file + suffix, int(first), int(last)))
    for m in DIRECT.finditer(body):
        path, first, last = m.groups()
        matches.append((m.start(), path, int(first), int(last or first)))
    for m in SPELLED.finditer(body):
        file, ranges = m.groups()
        if file.endswith(".tex"):
            source = GUIDE + file.removeprefix("docs/guide/")
            if source not in paths and "/" not in file:
                source = GUIDE + "chapters/" + file
        else:
            pre = LEAN + "New/Spanning/"
            candidates = [p for p in paths if p.startswith(pre) and p.endswith("/" + file)]
            if len(candidates) != 1:
                raise ValueError(f"ambiguous source {file}: {candidates}")
            source = candidates[0]
        for numbers in re.findall(NUMBER, ranges):
            ends = list(map(int, re.findall(r"[0-9]+", numbers)))
            matches.append((m.start(), source, ends[0], ends[-1]))
    for start, path, first, last in sorted(matches):
        yield report.relative_to(REPORT).as_posix(), body.count("\n", 0, start) + 1, path, first, last


def generate(repo, snapshot):
    listing = git(repo, "ls-tree", "-r", "-z", PIN, "--", GUIDE, LEAN)
    trees = {}
    for row in listing.rstrip(b"\0").split(b"\0"):
        meta, path = row.split(b"\t", 1)
        trees[path.decode()] = meta.split()[2].decode()
    sources = {}
    out = io.StringIO(newline="")
    writer = csv.writer(out, delimiter="\t", lineterminator="\n")
    writer.writerow(HEADERS)
    locations = 0
    inputs = list(sorted((REPORT / "sections").glob("*.tex")))
    if (REPORT / "report.tex").is_file():
        inputs.append(REPORT / "report.tex")
    for report in inputs:
        for own_file, own_line, path, lo, hi in cited_ranges(report, trees):
            oid = trees[path]
            if path not in sources:
                if snapshot is None:
                    data = git(repo, "cat-file", "blob", oid)
                else:
                    where = (snapshot / "guide" / path.removeprefix(GUIDE)
                             if path.startswith(GUIDE) else
                             snapshot / "grh" / "src" / path.removeprefix(LEAN))
                    data = where.read_bytes()
                framed = b"blob " + str(len(data)).encode() + b"\0" + data
                if hashlib.sha1(framed).hexdigest() != oid:
                    raise ValueError(f"source differs from pinned Git object: {path}")
                sources[path] = data.splitlines(keepends=True)
            lines = sources[path]
            if not 1 <= lo <= hi <= len(lines):
                raise ValueError(f"{own_file}:{own_line}: {path}:{lo}-{hi} outside 1..{len(lines)}")
            selected = lines[lo - 1:hi]
            digest = hashlib.sha256(b"".join(selected)).hexdigest()
            excerpt = next((" ".join(line.decode().split())[:110] for line in selected if line.strip()), "")
            writer.writerow((own_file, own_line, path, lo, hi, oid, digest, excerpt))
            locations += 1
    return out.getvalue(), locations, len(sources)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", required=True, type=Path)
    parser.add_argument("--snapshot", type=Path)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    data, locations, files = generate(args.repo, args.snapshot)
    output = REPORT / "evidence" / "anchors.tsv"
    if args.write:
        output.write_text(data, encoding="utf-8")
    elif output.read_text(encoding="utf-8") != data:
        raise SystemExit("Line manifest differs from pinned report citations.")
    print(f"{PIN}: {locations} citation ranges in {files} distinct source files verified.")


if __name__ == "__main__":
    main()
