#!/usr/bin/env python3
"""Reproduce the Lean source line counts for the verified manifest paths."""

import argparse
import json
from pathlib import Path
import re
import sys

from verify_sources import file_path, git_blob_sha1, load_manifest


SRC = "Analysis/GeneralizedRiemannHypothesis/Lean/grh/src/"
GRH = "Analysis/GeneralizedRiemannHypothesis/Lean/grh/"
CHAR_LITERAL = re.compile(r"'(?:[^'\\\n]|\\[^\n])'")


def mask_comments(text):
    """Mask nested /- -/ and -- comments, preserving newlines and quoted text.

    This is a lexical line measure, not a count of declarations or proof steps.
    The reviewed source has no raw/interpolated strings. Ordinary strings,
    escaped quotes, character literals and quoted identifiers are preserved.
    """
    out = []
    i, depth = 0, 0
    quoted = None
    while i < len(text):
        if depth:
            if text.startswith("/-", i):
                depth += 1
                out.extend("  ")
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                out.extend("  ")
                i += 2
            else:
                out.append("\n" if text[i] == "\n" else " ")
                i += 1
        elif quoted is not None:
            out.append(text[i])
            if quoted == '"' and text[i] == "\\" and i + 1 < len(text):
                out.append(text[i + 1])
                i += 2
            else:
                if text[i] == quoted:
                    quoted = None
                i += 1
        elif text.startswith("/-", i):
            depth = 1
            out.extend("  ")
            i += 2
        elif text.startswith("--", i):
            end = text.find("\n", i)
            if end < 0:
                end = len(text)
            out.extend(" " * (end - i))
            i = end
        elif text[i] in ('"', "«"):
            quoted = '"' if text[i] == '"' else "»"
            out.append(text[i])
            i += 1
        elif text[i] == "'" and (i == 0 or not (text[i - 1].isalnum()
                                                or text[i - 1] in "_'»")):
            match = CHAR_LITERAL.match(text, i)
            if match:
                out.append(match.group())
                i = match.end()
            else:
                out.append(text[i])
                i += 1
        else:
            out.append(text[i])
            i += 1
    if depth or quoted is not None:
        raise ValueError("Unclosed block comment or quoted text in lexical scan")
    return "".join(out)


def totals(records):
    return {
        "files": len(records),
        "bytes": sum(x["bytes"] for x in records),
        "physical_lines": sum(x["physical_lines"] for x in records),
        "nonblank_lines": sum(x["nonblank_lines"] for x in records),
        "nonblank_noncomment_lines": sum(x["nonblank_noncomment_lines"]
                                         for x in records),
    }


def count(repo_root, manifest):
    records = []
    for relative, wanted in sorted(manifest["files"].items()):
        if not relative.startswith(GRH) or not relative.endswith(".lean"):
            continue
        data = file_path(repo_root, relative).read_bytes()
        if git_blob_sha1(data) != wanted:
            raise ValueError(f"Source bytes do not match the pin: {relative}")
        text = data.decode("utf-8")
        if re.search(r'\br#+"|\b(?:s|m|f)!"', text):
            raise ValueError(f"Unsupported string syntax for lexical count: {relative}")
        records.append({
            "path": relative,
            "bytes": len(data),
            "physical_lines": len(text.splitlines()),
            "nonblank_lines": sum(bool(line.strip()) for line in text.splitlines()),
            "nonblank_noncomment_lines": sum(bool(line.strip())
                                              for line in mask_comments(text).splitlines()),
        })
    src_records = [x for x in records if x["path"].startswith(SRC)]
    return {
        "schema_version": 1,
        "commit": manifest["commit"],
        "methods": {
            "physical_lines": "UTF-8 text splitlines; an unterminated final line counts once.",
            "nonblank_lines": "Lines with at least one non-whitespace character.",
            "nonblank_noncomment_lines": (
                "Lexical count after masking Lean -- comments and nested /- -/ "
                "comments, preserving strings, character literals, quoted identifiers "
                "and newlines. Includes imports, declarations and commands. "
                "Not a Lean-parser count or a measure of proof complexity."
            ),
            "input_selection": "Only .lean paths present in sources.json; blob hashes checked before counting.",
        },
        "scopes": {
            GRH.rstrip("/"): totals(records),
            SRC.rstrip("/"): totals(src_records),
            (SRC + "Lib"): totals([x for x in src_records
                                   if x["path"].startswith(SRC + "Lib/")]),
            (SRC + "New"): totals([x for x in src_records
                                   if x["path"].startswith(SRC + "New/")]),
        },
        "lean_files_outside_src": [x for x in records if not x["path"].startswith(SRC)],
        "coverage_boundary": (
            "These are counts for the reviewed Lean/grh development, not all "
            "Lean files in ProveIt. Guide and proposal files are included in the "
            "provenance manifest but not these Lean source counts."
        ),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo_root", type=Path)
    parser.add_argument("--manifest", type=Path,
                        default=Path(__file__).resolve().parent.parent / "evidence/sources.json")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    try:
        result = count(args.repo_root, load_manifest(args.manifest))
    except (OSError, ValueError, KeyError) as exc:
        parser.error(str(exc))
    output = json.dumps(result, indent=2) + "\n"
    if args.output:
        args.output.write_text(output, encoding="utf-8")
    else:
        print(output, end="")
    return 0


if __name__ == "__main__":
    sys.exit(main())
