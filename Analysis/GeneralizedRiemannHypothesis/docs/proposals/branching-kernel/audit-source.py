#!/usr/bin/env python3
"""Inspect the pinned ProveIt source tree. No network or third-party packages."""
import argparse
from pathlib import Path
import re

PREFIX = Path("Analysis/GeneralizedRiemannHypothesis")
LEADING = "Lib/GLn/SchurModule/LeadingRows.lean"
BRANCH = "Lib/GLn/Branching/NormBound.lean"
MATRIX_CALL = "exists_branching_matrix"
DECL = re.compile(r"^(?:(?:private|noncomputable|protected)\s+)*(?:def|theorem|lemma|abbrev)\s+(\S+)", re.M)


def strip_comments(source):
    # Lean block comments may nest. Keep newlines for accurate line numbers.
    out = []
    depth = 0
    i = 0
    in_string = False
    while i < len(source):
        pair = source[i:i+2]
        c = source[i]
        if depth:
            if pair == "/-":
                depth += 1
                i += 2
            elif pair == "-/":
                depth -= 1
                i += 2
            else:
                if c == "\n":
                    out.append(c)
                i += 1
        elif in_string:
            out.append("\n" if c == "\n" else " ")
            if c == "\\":
                i += 2
            else:
                in_string = c != '"'
                i += 1
        elif pair == "--":
            stop = source.find("\n", i)
            i = len(source) if stop < 0 else stop
        elif pair == "/-":
            depth = 1
            out.append(" ")
            i += 2
        else:
            in_string = c == '"'
            out.append(" " if in_string else c)
            i += 1
    return "".join(out)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path, help="ProveIt checkout root")
    root = parser.parse_args().checkout / PREFIX / "Lean/grh/src"
    if not (root / LEADING).is_file():
        parser.error("Could not find the pinned LeadingRows.lean under the supplied checkout")
    files = {p.relative_to(root).as_posix(): p.read_text(encoding="utf-8")
             for p in sorted(root.rglob("*.lean"))}
    print("Lean files:", len(files))
    print("LeadingRows physical lines:", len(files[LEADING].splitlines()))
    print("NormBound candidate range: 124..294 inclusive =", 294-124+1)
    print("Gross combined footprint:", len(files[LEADING].splitlines()) + 171)
    code = {name:strip_comments(body) for name,body in files.items()}
    print("Direct LeadingRows importers:")
    for name,body in code.items():
        if re.search(r"^import\s+Lib\.GLn\.SchurModule\.LeadingRows\b",body,re.M):
            print(" ",name)
    print("Integral branching matrix declaration and direct uses:")
    for name,body in code.items():
        for n,line in enumerate(body.splitlines(),1):
            if re.search(r"\b"+MATRIX_CALL+r"\b",line):
                print(" ",name,n,line.strip()[:100])
    print("External references to declarations of the 124..294 block:")
    names = DECL.findall("\n".join(code[BRANCH].splitlines()[123:294]))
    references = [(f,s) for f,b in code.items() if f != BRANCH for s in names
                  if re.search(r"(?<![\w'])"+re.escape(s)+r"(?![\w'])",b)]
    print(" ",references)
    print("This is a textual screen. Elaboration and a build are independent checks.")


if __name__ == "__main__":
    main()
