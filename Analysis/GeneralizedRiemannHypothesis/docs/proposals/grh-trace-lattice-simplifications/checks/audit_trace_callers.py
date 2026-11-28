#!/usr/bin/env python3
"""Find named callers in the Lean source while ignoring Lean comments."""
import argparse
from collections import defaultdict
from pathlib import Path
import re


def without_comments(source):
    i, depth = 0, 0
    buf = []
    while i < len(source):
        if source[i:i + 2] == "/-":
            depth += 1
            i += 2
        elif depth and source[i:i + 2] == "-/":
            depth -= 1
            i += 2
        elif not depth and source[i:i + 2] == "--":
            newline = source.find("\n", i)
            i = len(source) if newline == -1 else newline
        else:
            char = source[i]
            buf.append(char if depth == 0 or char == "\n" else " ")
            i += 1
    return "".join(buf)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("src", type=Path, help="ProveIt's Lean/grh/src directory")
    args = parser.parse_args()
    target = args.src / "New/Spanning/RemainingTerms/SiegelLemma.lean"
    target_lines = without_comments(target.read_text()).splitlines()
    pattern = re.compile(r"^lemma (\w+)")
    names = {}
    for line, content in enumerate(target_lines, 1):
        match = pattern.match(content)
        if line >= 322 and match:
            names[match[1]] = line
    tokens = re.compile(r"\b(?:" + "|".join(names) + r")\b")
    users = defaultdict(list)
    for path in sorted(args.src.rglob("*.lean")):
        if path == target:
            continue
        raw = path.read_text()
        if not tokens.search(raw):
            continue
        for line, content in enumerate(without_comments(raw).splitlines(), 1):
            for match in tokens.finditer(content):
                users[match[0]].append(f"{path.relative_to(args.src)}:{line}")
    print("declaration\tline\texternal textual references")
    for name, line in names.items():
        print(f"{name}\t{line}\t" + ", ".join(users[name]))
    assert len(names) == 12
    assert set(name for name in names if users[name]) == {
        "finrank_ker_conjTranspose", "tsum_sublatticeDiscriminant_inv_le"}


if __name__ == "__main__":
    main()
