#!/usr/bin/env python3
"""Reproduce the pinned source-region and lexical-consumer audit.

Usage:
  python3 checks/audit_source.py --repo /path/to/ProveIt \
      --output audit/source_regions.json

Reads Git objects at PIN, regardless of the working tree's current revision.
Uses the Python standard library and Git. No repository source is copied to the
output. This is a lexical audit, not Lean elaboration or environment dependency
extraction; gross replacement regions are not measured net savings.
"""

from __future__ import annotations

import argparse
import hashlib
import io
import json
from pathlib import Path
import re
import subprocess


PIN = "9728890ff07679e97537b5c8ff90a9c948f867b7"
PREFIX = "Analysis/GeneralizedRiemannHypothesis/Lean/grh/src/"
POLY = "Lib/Weil/Fock/PolynomialVectors.lean"
OSC = "Lib/Weil/Fock/OscillatorPair.lean"
EXPECTED_HASHES = {
    POLY: "bac2b461d4f37714787e0fd5dcc45c0469b608b24a9dc3f631c9515c36ff3a1d",
    OSC: "717cf3ee2cb0732032509daa0bfb19963bcecd305b7202d8474f0f6c63356b23",
}
FIRST_REGIONS = [
    (POLY, 34, 54, "sesquilinear uniqueness"),
    (POLY, 83, 181, "coefficient recurrences and Fischer pairing"),
    (POLY, 250, 265, "tangent skew-adjointness helper"),
    (POLY, 304, 463, "Weil derivative identification"),
    (OSC, 112, 293, "harmonic coefficient chain"),
]
RETAINED_REGIONS = [
    (POLY, 239, 248, "determinant derivative"),
    (POLY, 267, 302, "norm-level derivative existence"),
]
FULL_REGIONS = [
    (POLY, 34, 54, "sesquilinear uniqueness"),
    (POLY, 83, 181, "coefficient recurrences and Fischer pairing"),
    (POLY, 239, 463, "full Weil derivative section"),
    (OSC, 112, 293, "harmonic coefficient chain"),
]
DECL = re.compile(
    r"^\s*(?:(?:private|protected|noncomputable|unsafe|partial)\s+)*"
    r"(?:lemma|theorem|def|abbrev)\s+([A-Za-z0-9_'.]+)", re.MULTILINE
)


def git(repo: Path, *args: str, input_bytes: bytes | None = None) -> bytes:
    return subprocess.run(
        ["git", "-C", str(repo), *args], check=True,
        input=input_bytes, stdout=subprocess.PIPE, stderr=subprocess.PIPE
    ).stdout


def strip_comments(text: str) -> str:
    """Mask nested Lean comments, preserving newlines and quoted strings.

    Ordinary escaped strings and Lean raw strings r#"..."# are recognized so
    comment markers within them are not interpreted as comments. The returned
    text is used for line counts and token references, not as a Lean parser.
    """
    out = list(text)
    i = 0
    depth = 0
    n = len(text)
    while i < n:
        if depth:
            if text.startswith("/-", i):
                out[i:i+2] = "  "
                depth += 1
                i += 2
            elif text.startswith("-/", i):
                out[i:i+2] = "  "
                depth -= 1
                i += 2
            else:
                if text[i] != "\n":
                    out[i] = " "
                i += 1
        elif text.startswith("/-", i):
            out[i:i+2] = "  "
            depth = 1
            i += 2
        elif text.startswith("--", i):
            end = text.find("\n", i)
            if end == -1:
                end = n
            out[i:end] = " " * (end-i)
            i = end
        else:
            raw = re.match(r'r(#+)"', text[i:]) if text[i] == "r" else None
            if raw:
                terminator = '"' + raw.group(1)
                end = text.find(terminator, i + len(raw.group(0)))
                i = n if end == -1 else end + len(terminator)
            elif text[i] == '"':
                i += 1
                while i < n:
                    if text[i] == "\\":
                        i += 2
                    elif text[i] == '"':
                        i += 1
                        break
                    else:
                        i += 1
            else:
                i += 1
    if depth:
        raise ValueError("Unterminated Lean block comment")
    return "".join(out)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    resolved = git(args.repo, "rev-parse", "--verify", PIN + "^{commit}").decode().strip()
    if resolved != PIN:
        raise ValueError("The requested pinned Git commit was not resolved exactly")

    tree = git(args.repo, "ls-tree", "-rz", PIN, PREFIX)
    objects = []
    for record in tree.split(b"\0"):
        if record:
            metadata, path = record.split(b"\t", 1)
            mode, kind, oid = metadata.split()
            name = path.decode("utf-8")
            if kind == b"blob" and name.endswith(".lean"):
                if not name.startswith(PREFIX):
                    raise ValueError("Unexpected source path in Git tree")
                objects.append((oid, name[len(PREFIX):]))
    # Reading only the selected blobs avoids archive's attribute traversal in
    # sparse partial clones, and does not depend on working-tree modifications.
    batch = io.BytesIO(git(args.repo, "cat-file", "--batch", input_bytes=
                          b"".join(oid + b"\n" for oid, _ in objects)))
    texts = {}
    for expected_oid, name in objects:
        header = batch.readline().split()
        if len(header) != 3 or header[:2] != [expected_oid, b"blob"]:
            raise ValueError("Unable to read pinned Git blob for " + name)
        data = batch.read(int(header[2]))
        if batch.read(1) != b"\n":
            raise ValueError("Malformed git cat-file output")
        texts[name] = data.decode("utf-8")
    hashes = {f: hashlib.sha256(texts[f].encode()).hexdigest() for f in EXPECTED_HASHES}
    if hashes != EXPECTED_HASHES:
        raise ValueError("Target source hashes differ from the reviewed snapshot")
    clean = {f: strip_comments(s) for f, s in texts.items()}
    declarations = {}
    for f in (POLY, OSC):
        declarations[f] = [
            {"name": m.group(1), "line": clean[f].count("\n", 0, m.start(1)) + 1}
            for m in DECL.finditer(clean[f])
        ]

    def region_data(spec):
        f, first, last, purpose = spec
        return {
            "file": f, "first": first, "last": last, "purpose": purpose,
            "physical_lines": last-first+1,
            "nonblank_code_lines": sum(
                bool(line.strip()) for line in clean[f].splitlines()[first-1:last]
            ),
            "declarations": [d for d in declarations[f] if first <= d["line"] <= last],
        }

    def collection(specs):
        regions = [region_data(r) for r in specs]
        return {
            "regions": regions,
            "total_physical_lines": sum(r["physical_lines"] for r in regions),
            "total_nonblank_code_lines": sum(r["nonblank_code_lines"] for r in regions),
            "declaration_count": sum(len(r["declarations"]) for r in regions),
        }

    first = collection(FIRST_REGIONS)
    full = collection(FULL_REGIONS)
    retained = collection(RETAINED_REGIONS)
    assert (first["total_physical_lines"], first["total_nonblank_code_lines"],
            first["declaration_count"]) == (478, 336, 17)
    assert (full["total_physical_lines"], full["total_nonblank_code_lines"],
            full["declaration_count"]) == (527, 369, 19)
    assert (retained["total_physical_lines"], retained["total_nonblank_code_lines"],
            retained["declaration_count"]) == (46, 33, 2)

    def inside(f, line, specs):
        return any(rf == f and a <= line <= b for rf, a, b, _ in specs)

    targeted = {
        d["name"]: (r["file"], d["line"])
        for r in full["regions"] for d in r["declarations"]
    }
    references = {name: [] for name in sorted(targeted)}
    patterns = {
        name: re.compile(r"(?<![A-Za-z0-9_'])" + re.escape(name) + r"(?![A-Za-z0-9_'])")
        for name in references
    }
    for f in sorted(clean):
        for line_number, line in enumerate(clean[f].splitlines(), start=1):
            for name, pattern in patterns.items():
                if (f, line_number) != targeted[name] and pattern.search(line):
                    references[name].append({
                        "file": f, "line": line_number,
                        "in_first_port_region": inside(f, line_number, FIRST_REGIONS),
                        "in_full_replacement_region": inside(f, line_number, FULL_REGIONS),
                    })
    result = {
        "repository": "VladimirReshetnikov/ProveIt", "commit": PIN,
        "source_prefix": PREFIX, "lean_source_files_scanned": len(texts),
        "target_sha256": hashes,
        "recommended_first_port": first,
        "retained_in_first_port": retained,
        "additional_retained_blank_lines": {POLY: [249, 266, 303]},
        "full_derivative_replacement_comparison": full,
        "token_reference_scan": references,
        "scope_note": (
            "Reads pinned Git objects; comments removed with nested-comment handling. "
            "References are lexical occurrences, excluding the declaration line, "
            "not Lean environment dependency extraction. String literals are retained. "
            "Counts are gross source intervals, not net deletions. New kernel, Gaussian "
            "adapters, finite-jet algebra and public wrappers must be charged against them. "
            "The recommended first port preserves the existing norm-level derivative "
            "existence and determinant derivative lemmas."
        ),
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(result, indent=2, ensure_ascii=False) + "\n")
    print("Pinned source hashes matched; " + str(len(texts)) + " Lean source files scanned.")
    print("First port: 478 physical / 336 nonblank code lines / 17 declarations.")
    print("Retained existence: 46 physical / 33 code lines / 2 declarations.")
    print("Full comparison: 527 physical / 369 code lines / 19 declarations.")
    print("Lexical audit written to " + str(args.output))


if __name__ == "__main__":
    main()
