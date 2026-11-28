#!/usr/bin/env python3
"""Reproduce the lexical consumer and physical-line audit of the Schur proposal.

This is a source audit, not a Lean dependency checker or compilation test.
Usage: python audit_schur_scope.py [src-directory] [output-directory]
"""
from __future__ import annotations

import collections
import csv
import hashlib
import json
from pathlib import Path
import re
import sys

COMMIT = "f05a07be3bda29ddd100931fdb4bb28aeeaaa52b"
SRC = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).parent / "source"
OUT = Path(sys.argv[2]) if len(sys.argv) > 2 else Path(__file__).parent
TARGET = "Lib/DiscreteSeries/Bessel/SchurBound.lean"
REPO_PREFIX = "Analysis/GeneralizedRiemannHypothesis/Lean/grh/src/"
URL = f"https://github.com/VladimirReshetnikov/ProveIt/blob/{COMMIT}/"

# Explicit physical boundaries avoid equating broad affected ranges to net savings.
REPLACE = [(312, 338), (360, 537), (541, 548), (578, 621)]
DECLS = [
    ("integral_smul_convolve", 314, 318, "delete_helper"),
    ("inner_convolve", 322, 324, "delete_helper"),
    ("continuous_of_inner_eq", 330, 338, "delete_helper"),
    ("isBoundedMeasurable_of_inner_eq", 370, 378, "delete_helper"),
    ("inner_convolve_eq", 383, 392, "delete_helper"),
    ("norm_convolve_sq", 397, 415, "delete_helper"),
    ("integrable_inner_convolve", 420, 431, "delete_helper"),
    ("integral_inner_convolve_mul", 437, 472, "delete_helper"),
    ("enorm_sq_le_of_forall_mem_inner_sq_le", 477, 489, "delete_helper"),
    ("enorm_integral_convolve_sq_le", 495, 535, "delete_helper"),
    ("memLp_two", 545, 548, "delete_helper"),
    ("lintegral_sq_convolve_convolve_le", 570, 621, "preserve_statement_replace_proof"),
    ("lintegral_enorm_sq", 118, 121, "retain"),
    ("integral_inv_mul_translate", 125, 130, "retain"),
    ("convolve_star", 134, 142, "retain"),
    ("integrable_convolve", 147, 149, "retain"),
    ("continuous_convolve", 154, 169, "retain"),
    ("convolve_right", 173, 178, "retain"),
    ("integrable_smul", 184, 186, "retain"),
    ("convolve_assoc", 190, 198, "retain"),
    ("identDistrib_norm_translate", 206, 213, "retain"),
    ("integrable_prod_translate", 219, 234, "retain"),
    ("integral_inner_convolve", 240, 256, "retain"),
    ("integral_inner_translate", 262, 308, "retain"),
    ("integral_mul_conj_translate", 343, 358, "retain"),
    ("apply_one_nonneg", 554, 560, "retain"),
]


def strip_comments_and_strings(s: str) -> str:
    """Preserve character positions/newlines while masking Lean comments/strings."""
    out = list(s)
    i, depth, string = 0, 0, False
    while i < len(s):
        if depth:
            if s.startswith("/-", i):
                out[i:i+2] = "  "
                depth += 1
                i += 2
            elif s.startswith("-/", i):
                out[i:i+2] = "  "
                depth -= 1
                i += 2
            else:
                if s[i] != "\n":
                    out[i] = " "
                i += 1
        elif string:
            if s[i] == "\\" and i + 1 < len(s):
                out[i] = " "
                if s[i+1] != "\n":
                    out[i+1] = " "
                i += 2
            elif s[i] == '"':
                out[i] = " "
                string = False
                i += 1
            else:
                if s[i] != "\n":
                    out[i] = " "
                i += 1
        elif s.startswith("/-", i):
            out[i:i+2] = "  "
            depth = 1
            i += 2
        elif s.startswith("--", i):
            j = s.find("\n", i)
            if j < 0:
                j = len(s)
            out[i:j] = " " * (j-i)
            i = j
        elif s[i] == '"':
            out[i] = " "
            string = True
            i += 1
        else:
            i += 1
    return "".join(out)


def write_csv(name: str, rows: list[dict]):
    with (OUT/name).open("w", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(f, fieldnames=list(rows[0]))
        w.writeheader()
        w.writerows(rows)


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    files = sorted(SRC.rglob("*.lean"))
    raw = {str(p.relative_to(SRC)): p.read_text(encoding="utf-8") for p in files}
    manifest_path = Path(__file__).resolve().parents[1] / "audit" / "source_manifest.json"
    expected = json.loads(manifest_path.read_text(encoding="utf-8"))
    if expected["commit"] != COMMIT:
        raise SystemExit("Source manifest commit does not match audit commit")
    expected_files = {entry["path"]: entry for entry in expected["files"]}
    if set(raw) != set(expected_files):
        raise SystemExit("Lean source file inventory differs from pinned manifest")
    mismatches = [path for path in raw if hashlib.sha256((SRC/path).read_bytes()).hexdigest()
                  != expected_files[path]["sha256"]]
    if mismatches:
        raise SystemExit("Source hashes differ from pinned snapshot: " + ", ".join(mismatches))
    code = {p: strip_comments_and_strings(s) for p, s in raw.items()}
    consumers = []
    declarations = []
    for name, start, end, action in DECLS:
        if name not in code[TARGET].splitlines()[start-1]:
            raise SystemExit(f"Declaration anchor differs: {name}, line {start}")
        pattern = re.compile(r"(?<![\w'])" + re.escape(name) + r"(?![\w'])")
        internal, external = [], []
        for path, text in code.items():
            for i, line in enumerate(text.splitlines(), 1):
                if pattern.search(line) and not (path == TARGET and i == start):
                    scope = "same_file" if path == TARGET else "other_file"
                    record = dict(declaration=name, action=action, consumer_file=path,
                                  consumer_line=i, scope=scope,
                                  source_url=URL+REPO_PREFIX+path+f"#L{i}")
                    consumers.append(record)
                    (internal if scope == "same_file" else external).append(f"{path}:{i}")
        declarations.append(dict(
            declaration=name, action=action, file=TARGET, declaration_start=start,
            declaration_end=end, declaration_physical_lines=end-start+1,
            internal_occurrences=len(internal), external_occurrences=len(external),
            external_locations="; ".join(external),
            source_url=URL+REPO_PREFIX+TARGET+f"#L{start}-L{end}"))

    segments = [
        (312, 338, "remove", "Three obsolete helpers; includes two internal blank lines"),
        (340, 358, "retain", "Scalar translated-product orthogonality"),
        (360, 537, "replace", "Complete Orbit section: seven helper theorems"),
        (539, 540, "retain", "Section heading and separating blank line"),
        (541, 548, "remove", "memLp_two helper; no longer needed for direct integral proof"),
        (550, 560, "retain", "Kernel value at identity is nonnegative"),
        (562, 577, "retain_interface", "Public theorem documentation and statement"),
        (578, 621, "replace", "Old public theorem proof body"),
    ]
    lines = raw[TARGET].splitlines()
    masked_lines = code[TARGET].splitlines()
    spans = []
    for start, end, action, description in segments:
        spans.append(dict(
            file=TARGET, start=start, end=end, inclusive_physical_lines=end-start+1,
            nonblank_lines=sum(bool(x.strip()) for x in lines[start-1:end]),
            nonblank_code_lines=sum(bool(x.strip()) for x in masked_lines[start-1:end]),
            action=action, description=description,
            source_url=URL+REPO_PREFIX+TARGET+f"#L{start}-L{end}"))
    write_csv("schur_declarations.csv", declarations)
    write_csv("schur_consumers.csv", consumers)
    write_csv("schur_source_spans.csv", spans)

    imports = {p[:-5].replace("/", "."): re.findall(r"^import\s+([^\n]+)", text, re.M)
               for p, text in code.items()}
    imports = {p: [s for line in ls for s in line.split()] for p, ls in imports.items()}
    target_module = TARGET[:-5].replace("/", ".")
    queue = collections.deque([["New.Main"]])
    seen = set()
    import_path = None
    while queue:
        path = queue.popleft()
        p = path[-1]
        if p in seen:
            continue
        seen.add(p)
        if p == target_module:
            import_path = path
            break
        queue.extend(path+[q] for q in imports.get(p, []))

    summary = dict(
        commit=COMMIT,
        source_manifest_verified=True,
        declaration_anchors_verified=True,
        source_file_count=len(files),
        source_total_physical_lines=sum(len(s.splitlines()) for s in raw.values()),
        target_file=TARGET,
        target_sha256=hashlib.sha256(raw[TARGET].encode()).hexdigest(),
        target_physical_lines=len(lines),
        gross_old_material_physical_lines=sum(b-a+1 for a,b in REPLACE),
        gross_old_material_nonblank_code_lines=sum(
            bool(x.strip()) for a,b in REPLACE for x in masked_lines[a-1:b]),
        obsolete_helper_declarations=sum(a == "delete_helper" for _,_,_,a in DECLS),
        obsolete_helper_external_occurrences=sum(d["external_occurrences"] for d in declarations
                                                 if d["action"] == "delete_helper"),
        public_theorem_external_occurrences=next(d["external_occurrences"] for d in declarations
            if d["declaration"] == "lintegral_sq_convolve_convolve_le"),
        import_path_from_New_Main=import_path,
        qualification="Lexical source audit only. Counts include explicit physical lines; net savings require an implemented replacement. Comment/string references are excluded from consumer counts.")
    (OUT/"schur_scope_summary.json").write_text(json.dumps(summary, indent=2)+"\n")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
