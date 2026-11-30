#!/usr/bin/env python3
"""Move the guide's pinned ProveIt revision to a new commit.

Run from a ProveIt checkout whose working tree holds the Lean sources of the new revision:

    python3 notes/repin.py <new-commit>

The script needs Python 3 and git. It

* rewrites the line, blob hash and permalink of every row of source-map.tsv, after finding the
  declaration in the current file (it stops if a declaration is gone: edit the row first);
* moves every \\srcline{path}{line}{text} anchor in chapters/*.tex to the current line of the
  declaration that stood at that line in the old revision;
* keeps every \\srcrange{path}{first}{last}{text} anchor whose file is unchanged, and stops,
  listing them, if a ranged anchor points into a changed file;
* recomputes the ProveIt column of upstream-comparison.tsv;
* replaces the old revision by the new one in riemann.tex, README.md, check_sources.py,
  zeta-concordance.txt and chapters/concordance.tex;
* prints the counts quoted in README.md and in the source record of chapters/concordance.tex.

It does not edit prose. The old revision is read from \\proveitrev in riemann.tex.
"""
import csv
import hashlib
import re
import subprocess
import sys
from pathlib import Path
from urllib.parse import quote

GUIDE = Path(__file__).resolve().parent.parent
GRH = GUIDE.parent.parent / "Lean" / "grh"
PREFIX = "Analysis/GeneralizedRiemannHypothesis/Lean/grh/"
DECL = r"\b(?:theorem|lemma|def|abbrev|structure|class|inductive|instance)\s+(?:_root_\.)?"
FIELDS = ("topic", "mathematical_role", "declaration_as_written", "path_from_grh",
          "line", "git_blob_sha1", "permalink")


def git(*args):
    return subprocess.run(["git", "-C", str(GUIDE), *args], capture_output=True, check=True,
                          encoding="utf-8").stdout


def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode("ascii") + b"\0" + data).hexdigest()


def find(lines, name):
    pattern = re.compile(DECL + re.escape(name) + r"(?=\s|:|\{|\(|\[|$)")
    return [i + 1 for i, line in enumerate(lines) if pattern.search(line)]


def declaration_at(lines, number):
    """Name of the declaration whose header is at, or last before, the given line."""
    pattern = re.compile(DECL + r"([^\s:({\[]+)")
    for i in range(min(number, len(lines)) - 1, -1, -1):
        match = pattern.search(lines[i])
        if match and not lines[i].startswith((" ", "\t")):
            return match.group(1)
    return None


def main():
    if len(sys.argv) != 2 or not re.fullmatch(r"[0-9a-f]{40}", sys.argv[1]):
        raise SystemExit(__doc__)
    new = sys.argv[1]
    main_tex = (GUIDE / "riemann.tex").read_text(encoding="utf-8")
    old = re.search(r"\\newcommand\{\\proveitrev\}\{([0-9a-f]{40})\}", main_tex).group(1)
    base = f"https://github.com/VladimirReshetnikov/ProveIt/blob/{new}/{PREFIX}"
    current = {}

    def source(relative):
        if relative not in current:
            data = (GRH / relative).read_bytes()
            current[relative] = (blob(data), data.decode("utf-8").splitlines())
        return current[relative]

    # 1. The declaration index.
    index = GUIDE / "notes" / "source-map.tsv"
    with index.open(encoding="utf-8", newline="") as stream:
        rows = list(csv.DictReader(stream, delimiter="\t"))
    missing = []
    for row in rows:
        relative, name = row["path_from_grh"], row["declaration_as_written"]
        if not (GRH / relative).exists():
            missing.append((name, relative)); continue
        digest, lines = source(relative)
        hits = find(lines, name)
        if not hits:
            missing.append((name, relative)); continue
        old_line = int(row["line"])
        line = min(hits, key=lambda h: abs(h - old_line))
        row.update(line=str(line), git_blob_sha1=digest,
                   permalink=f"{base}{quote(relative)}#L{line}")
    if missing:
        for name, relative in missing:
            print("missing:", name, relative)
        raise SystemExit("Edit these rows of source-map.tsv and run again.")
    with index.open("w", encoding="utf-8", newline="") as stream:
        writer = csv.DictWriter(stream, FIELDS, delimiter="\t", lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)

    # 2. Line anchors in the chapters.
    # A range \srcrange{path}{first}{last}{text} cannot be relocated by a declaration name, so
    # it is kept when its file is unchanged and otherwise reported for revision by hand.
    ranges = re.compile(r"\\srcrange\{([^}]*)\}\{(\d+)\}\{(\d+)\}")
    stale = []
    for path in sorted((GUIDE / "chapters").glob("*.tex")):
        for match in ranges.finditer(path.read_text(encoding="utf-8")):
            relative = f"src/{match.group(1)}.lean"
            if git("show", f"{old}:{PREFIX}{relative}").splitlines() != source(relative)[1]:
                stale.append(f"{path.name}: {match.group(0)}")
    if stale:
        print("\n".join(stale))
        raise SystemExit("These line ranges point into changed files; revise them by hand and run again.")
    anchor = re.compile(r"\\srcline\{([^}]*)\}\{(\d+)\}")
    moved = 0
    for path in sorted((GUIDE / "chapters").glob("*.tex")):
        text = path.read_text(encoding="utf-8")

        def relocate(match):
            nonlocal moved
            relative = f"src/{match.group(1)}.lean"
            before = git("show", f"{old}:{PREFIX}{relative}").splitlines()
            if before == source(relative)[1]:
                return match.group(0)
            name = declaration_at(before, int(match.group(2)))
            hits = find(source(relative)[1], name) if name else []
            if not hits:
                raise SystemExit(f"{path.name}: cannot move {match.group(0)} ({name})")
            line = min(hits, key=lambda h: abs(h - int(match.group(2))))
            moved += line != int(match.group(2))
            return f"\\srcline{{{match.group(1)}}}{{{line}}}"

        updated = anchor.sub(relocate, text)
        if updated != text:
            path.write_text(updated, encoding="utf-8", newline="\n")

    # 3. The comparison with the upstream readable edition.
    table = GUIDE / "notes" / "upstream-comparison.tsv"
    with table.open(encoding="utf-8", newline="") as stream:
        upstream = {row[0]: row[2] for row in list(csv.reader(stream, delimiter="\t"))[1:]}
    paths = sorted(p.relative_to(GRH / "src").as_posix() for p in (GRH / "src").rglob("*.lean"))
    counts = {"identical": 0, "different": 0, "absent upstream": 0}
    with table.open("w", encoding="utf-8", newline="") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(["path_under_src", f"ProveIt_blob_{new[:8]}", "upstream_blob_72fead10",
                         "comparison"])
        for relative in paths:
            ours = source("src/" + relative)[0]
            theirs = upstream.get(relative, "")
            verdict = ("absent upstream" if not theirs else
                       "identical" if ours == theirs else "different")
            counts[verdict] += 1
            writer.writerow([relative, ours, theirs, verdict])
    removed = sorted(set(upstream) - set(paths))

    # 4. The revision itself, and the tree of the Lean directory at that revision.
    old_tree = git("rev-parse", f"{old}:{PREFIX.rstrip('/')}").strip()
    tree = git("rev-parse", f"{new}:{PREFIX.rstrip('/')}").strip()
    for relative in ("riemann.tex", "README.md", "notes/check_sources.py",
                     "notes/zeta-concordance.txt", "chapters/concordance.tex"):
        path = GUIDE / relative
        text = path.read_text(encoding="utf-8")
        spaced = lambda h: r"\allowbreak{}".join(h[i:i + 8] for i in range(0, 40, 8))
        text = text.replace(old, new).replace(spaced(old), spaced(new))
        text = text.replace(old_tree, tree).replace(spaced(old_tree), spaced(tree))
        text = text.replace(f"\\newcommand{{\\proveitshort}}{{{old[:8]}}}",
                            f"\\newcommand{{\\proveitshort}}{{{new[:8]}}}")
        path.write_text(text, encoding="utf-8", newline="\n")

    # 5. Numbers quoted in the prose.
    changed = [n for n in git("diff", "--name-only", old, new, "--", f":/{PREFIX}src").split()
               if n.endswith(".lean")]
    print(f"revision {old[:8]} -> {new[:8]}; tree of Lean/grh: {tree}")
    print(f"source-map: {len(rows)} declarations in {len({r['path_from_grh'] for r in rows})} "
          f"files; {moved} chapter anchors moved")
    print(f"Lean sources under src: {len(paths)}; upstream comparison: {counts}; "
          f"{len(removed)} upstream paths no longer present here")
    print(f"Lean files changed between the two revisions: {len(changed)}")


if __name__ == "__main__":
    main()
