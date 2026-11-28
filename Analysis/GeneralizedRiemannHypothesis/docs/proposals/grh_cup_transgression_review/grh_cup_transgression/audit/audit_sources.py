#!/usr/bin/env python3
"""Reproduce the static source-boundary audit using Python's standard library.

Usage:
  python3 audit_sources.py --repo /path/to/ProveIt --output source_boundary_scan.json

--repo may name the repository root or its Analysis/.../Lean/grh directory.
This script does not invoke Lean, Lake, a compiler, or the network. It reads the
working-tree sources and uses git only for source provenance. This is a heuristic
source scan, not an elaborated dependency/axiom audit, a kernel replay, or a proof
of the mathematical claims. Imported Mathlib, generated declarations, compiled
objects, and semantic changes in elaboration are outside its coverage.
"""

import argparse
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path

PROJECT_SUFFIX = Path("Analysis/GeneralizedRiemannHypothesis/Lean/grh")
SENSITIVE_TOKENS = (
    "axiom", "sorry", "admit", "unsafe", "implemented_by", "extern",
    "native_decide", "unchecked", "trustLevel", "sorryAx", "mkSorry", "addDecl",
)
DISCLAIMER = (
    "Heuristic static scan of this project's physical src/**/*.lean files; "
    "not an elaborated dependency or axiom audit, not a Lean build, and not a "
    "kernel replay. Imported Mathlib, generated declarations, compiled objects "
    "and semantic effects of elaboration are not analyzed. Token absence alone "
    "does not establish proof validity. Import closure is at module level, not "
    "at declaration or proof-term level."
)


def git(project, *args):
    """Run read-only git commands, without a shell; tolerate source-only copies."""
    try:
        result = subprocess.run(
            ["git", "-C", str(project), *args],
            check=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            text=True,
        )
        return result.stdout.strip()
    except (OSError, subprocess.CalledProcessError):
        return None


def find_project(path):
    path = Path(path).expanduser().resolve()
    for candidate in (path, path / PROJECT_SUFFIX):
        if (candidate / "src/Main.lean").is_file() and (candidate / "lean-toolchain").is_file():
            return candidate
    raise ValueError("--repo must identify the ProveIt root or the Lean/grh project directory")


def blank(text):
    """Keep line and character offsets while erasing non-code text."""
    return "".join("\n" if c == "\n" else " " for c in text)


def strip_comments_and_strings(source):
    """Erase nested /- -/ comments, -- comments, strings and char literals.

    Ordinary and Lean-style r###\"raw strings\"### are handled. Interpolated
    strings are conservatively treated as whole string literals. This is not a
    full Lean parser; the report records unterminated lexical constructs.
    """
    out = []
    warnings = []
    i, size = 0, len(source)
    while i < size:
        if source.startswith("/-", i):
            start, depth = i, 1
            i += 2
            while i < size and depth:
                if source.startswith("/-", i):
                    depth += 1
                    i += 2
                elif source.startswith("-/", i):
                    depth -= 1
                    i += 2
                else:
                    i += 1
            if depth:
                warnings.append({"line": source.count("\n", 0, start) + 1,
                                 "kind": "unterminated_block_comment"})
            out.append(blank(source[start:i]))
        elif source.startswith("--", i):
            end = source.find("\n", i)
            end = size if end < 0 else end
            out.append(blank(source[i:end]))
            i = end
        elif source[i] == "r" and (m := re.match(r'r(#+)"', source[i:])):
            start = i
            delimiter = '"' + m.group(1)
            i += len(m.group(0))
            end = source.find(delimiter, i)
            if end < 0:
                warnings.append({"line": source.count("\n", 0, start) + 1,
                                 "kind": "unterminated_raw_string"})
                i = size
            else:
                i = end + len(delimiter)
            out.append(blank(source[start:i]))
        elif source[i] == '"':
            start = i
            i += 1
            closed = False
            while i < size:
                if source[i] == "\\":
                    i = min(size, i + 2)
                elif source[i] == '"':
                    i += 1
                    closed = True
                    break
                else:
                    i += 1
            if not closed:
                warnings.append({"line": source.count("\n", 0, start) + 1,
                                 "kind": "unterminated_string"})
            out.append(blank(source[start:i]))
        elif source[i] == "'" and (m := re.match(r"'(?:\\.|[^'\\\n])'", source[i:])):
            # Avoid mistaking the quote character in '"' for the start of a string.
            out.append(blank(m.group(0)))
            i += len(m.group(0))
        else:
            out.append(source[i])
            i += 1
    return "".join(out), warnings


def physical_lines(data):
    return data.count(b"\n") + int(bool(data) and not data.endswith(b"\n"))


def audit(project):
    src = project / "src"
    files = sorted(src.rglob("*.lean"), key=lambda p: p.relative_to(src).as_posix())
    code = {}
    file_records = []
    lexical_warnings = []
    aggregate_hash = hashlib.sha256()
    for path in files:
        relative = path.relative_to(src).as_posix()
        module = ".".join(path.relative_to(src).with_suffix("").parts)
        data = path.read_bytes()
        stripped, warnings = strip_comments_and_strings(data.decode("utf-8"))
        code[module] = stripped
        file_records.append({"path": "src/" + relative, "module": module,
                             "bytes": len(data), "physical_lines": physical_lines(data),
                             "sha256": hashlib.sha256(data).hexdigest()})
        lexical_warnings.extend({"module": module, **warning} for warning in warnings)
        aggregate_hash.update(relative.encode("utf-8") + b"\0" + data + b"\0")

    sensitive = re.compile(r"\b(?:" + "|".join(map(re.escape, SENSITIVE_TOKENS)) + r")\b")
    hits = []
    imports = {}
    for module, text in code.items():
        for match in sensitive.finditer(text):
            hits.append({"module": module, "line": text.count("\n", 0, match.start()) + 1,
                         "word": match.group(0)})
        imports[module] = [
            name
            for line in re.findall(r"^\s*(?:(?:public|private|meta)\s+)?import\s+([^\n]+)",
                                   text, re.MULTILINE)
            for name in line.split()
        ]

    seen, pending, external = set(), ["Main"], set()
    while pending:
        module = pending.pop()
        if module in seen:
            continue
        seen.add(module)
        for dependency in imports.get(module, []):
            if dependency in code:
                pending.append(dependency)
            else:
                external.add(dependency)

    manifest_path = project / "lake-manifest.json"
    manifest = json.loads(manifest_path.read_text(encoding="utf-8")) if manifest_path.is_file() else {}
    mathlib = next((p for p in manifest.get("packages", []) if p.get("name") == "mathlib"), None)
    repo_root_text = git(project, "rev-parse", "--show-toplevel")
    project_rel = (project.relative_to(Path(repo_root_text)).as_posix()
                   if repo_root_text else None)
    version_files = {}
    for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
        path = project / name
        if path.is_file():
            data = path.read_bytes()
            version_files[name] = {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest()}
    source_status = git(project, "status", "--porcelain", "--untracked-files=no", "--",
                        "src", "lean-toolchain", "lakefile.toml", "lake-manifest.json")
    tracked_sources = git(project, "ls-files", "--", "src")
    tracked_lean_count = (sum(line.endswith(".lean") for line in tracked_sources.splitlines())
                          if tracked_sources is not None else None)
    return {
        "schema_version": 1,
        "disclaimer": DISCLAIMER,
        "provenance": {
            "source_pin": git(project, "rev-parse", "HEAD"),
            "project_relative_to_repository": project_rel,
            "lean_toolchain": (project / "lean-toolchain").read_text(encoding="utf-8").strip(),
            "mathlib": ({key: mathlib.get(key) for key in ("url", "rev", "inputRev")}
                        if mathlib else None),
            "tracked_source_or_version_file_changes": source_status.splitlines() if source_status else [],
            "git_available_for_provenance": repo_root_text is not None,
            "version_files": version_files,
        },
        "source_file_count": len(files),
        "tracked_lean_source_file_count": tracked_lean_count,
        "source_physical_lines": sum(record["physical_lines"] for record in file_records),
        "source_bytes": sum(record["bytes"] for record in file_records),
        "aggregate_source_sha256": aggregate_hash.hexdigest(),
        "aggregate_hash_encoding": "For each src-relative path in lexical order: UTF-8 path, NUL, raw bytes, NUL.",
        "sensitive_tokens_scanned": list(SENSITIVE_TOKENS),
        "sensitive_token_matches_outside_comments_strings": hits,
        "lexical_warnings": lexical_warnings,
        "Main_internal_import_closure_files": len(seen),
        "external_imports": sorted(external),
        "internal_modules_outside_Main_import_closure": sorted(set(code) - seen),
        "Challenge_in_Main_import_closure": "Challenge" in seen or "Challenge" in external,
        "files": file_records,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--repo", required=True, help="Local ProveIt checkout or Lean/grh project directory")
    parser.add_argument("--output", type=Path, help="Write JSON here; otherwise write it to standard output")
    args = parser.parse_args()
    try:
        report = audit(find_project(args.repo))
        rendered = json.dumps(report, indent=2, ensure_ascii=False) + "\n"
        if args.output:
            args.output.write_text(rendered, encoding="utf-8")
        else:
            sys.stdout.write(rendered)
    except (OSError, ValueError, UnicodeError) as exc:
        parser.exit(2, f"audit error: {exc}\n")


if __name__ == "__main__":
    main()
