#!/usr/bin/env python3
"""Trace local source imports and scan selected tokens. This does not elaborate Lean."""

import argparse
from collections import Counter
from pathlib import Path
import re
import sys

# Outside block comments, consume line comments and string literals before looking
# for further delimiters. The character literal for a quotation mark is included
# so that it cannot start a string. Preserve newlines for line-level diagnostics.
SPECIAL = re.compile(r'''--[^\n]*|/-|'\"'|"(?:\\[\s\S]|[^"\\])*"''')
BLOCK = re.compile(r"/-|-/")
IMPORT = re.compile(r"^[ \t]*(?:(?:public|private|meta)[ \t]+)*import[ \t]+(.*)$")
MODULE = re.compile(r"[A-Za-z_][A-Za-z_0-9'.]*")
TOKENS = ("sorry", "admit", "sorryAx", "axiom", "native_decide")
WORDS = re.compile(r"(?<![\w'])(" + "|".join(TOKENS) + r")(?![\w'])")


def visible_code(text):
    pieces = []
    index = 0
    while match := SPECIAL.search(text, index):
        pieces.append(text[index:match.start()])
        end = match.end()
        if match.group() == "/-":
            depth = 1
            while depth:
                delimiter = BLOCK.search(text, end)
                if delimiter is None:
                    raise ValueError("unterminated nested comment")
                depth += 1 if delimiter.group() == "/-" else -1
                end = delimiter.end()
        pieces.append(" " + "\n" * text.count("\n", match.start(), end))
        index = end
    pieces.append(text[index:])
    return "".join(pieces)


def inspect(path):
    dependencies = set()
    hits = []
    code = visible_code(path.read_text(encoding="utf-8"))
    for number, line in enumerate(code.splitlines(), 1):
        if match := IMPORT.match(line):
            for name in match[1].split():
                if MODULE.fullmatch(name) is None:
                    raise ValueError(f"unsupported import syntax in {path.name} at {number}: {name}")
                dependencies.add(name)
        hits.extend((token, number) for token in WORDS.findall(line))
    return dependencies, hits


def closure(root, catalog):
    pending = [root]
    visited = set()
    external = set()
    while pending:
        module = pending.pop()
        if module in visited:
            continue
        visited.add(module)
        for name in catalog[module][0]:
            if name in catalog:
                pending.append(name)
            elif name.split(".")[0] in {"New", "Lib", "Main", "Statements", "Challenge"}:
                raise ValueError("unresolved project import " + name + " from " + module)
            else:
                external.add(name)
    return visited, external


def print_scan(label, modules, catalog):
    hits = [(name, token, line) for name in sorted(modules) for token, line in catalog[name][1]]
    frequencies = Counter(token for _, token, _ in hits)
    print(label + " lexical counts: " + ", ".join(f"{token}={frequencies[token]}" for token in TOKENS))
    for name, token, line in hits:
        print(f"  {name}:{line}  {token}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("package", type=Path, help="the verified Lean/grh directory")
    args = parser.parse_args()
    src = args.package / "src"
    paths = {".".join(p.relative_to(src).with_suffix("").parts): p for p in src.rglob("*.lean")}
    paths["Challenge"] = args.package / "Challenge.lean"
    catalog = {name: inspect(path) for name, path in paths.items()}
    reached, external = closure("Main", catalog)
    comparator, comparator_external = closure("Challenge", catalog)
    print("Source text only; external imports are terminal vertices.")
    print(f"Project modules in src: {len(paths) - 1}")
    print(f"Local modules reachable from Main including itself: {len(reached)}")
    print(f"Local import edges within this closure: {sum(len(catalog[name][0] & reached) for name in reached)}")
    print("Local source modules outside the Main closure: " + (", ".join(sorted(paths.keys() - reached - {"Challenge"})) or "(none)"))
    print("Directly named external imports in the Main closure: " + ", ".join(sorted(external)))
    print("Challenge reachable from Main: " + str("Challenge" in reached))
    print("Challenge's local closure: " + ", ".join(sorted(comparator)))
    print("Challenge's external imports: " + ", ".join(sorted(comparator_external)))
    print_scan("Main closure", reached, catalog)
    print_scan("Challenge alone", {"Challenge"}, catalog)
    print("An import is a module-level dependency. This scan does not compute the transitive dependencies or axioms of individual declarations.")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError) as exc:
        sys.exit(str(exc))
