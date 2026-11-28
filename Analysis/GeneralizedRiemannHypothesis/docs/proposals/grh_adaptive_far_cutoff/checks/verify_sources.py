#!/usr/bin/env python3
"""Read-only Git/source provenance checks. This does not run or validate Lean.

Usage:
    python3 checks/verify_sources.py /path/to/ProveIt --output audit/source_checks.json

The pinned commit must already exist in the repository's object database.
The checkout need not be at that commit. No network calls or repository writes
are performed. The optional later-commit comparison is reported as unavailable
when that object is absent; the pinned-source verification remains mandatory.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys


def git(repo: Path, *args: str, input_data: bytes | None = None) -> bytes:
    p = subprocess.run(["git", "-C", str(repo), *args], input=input_data,
                       stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if p.returncode:
        raise RuntimeError("git " + " ".join(args[:3]) + ": " +
                           p.stderr.decode("utf-8", "replace").strip())
    return p.stdout


def tracked(repo: Path, rev: str, roots: list[str]) -> dict[str, str]:
    entries = git(repo, "ls-tree", "-r", "-z", rev, "--", *roots)
    result = {}
    for entry in entries.split(b"\0"):
        if not entry:
            continue
        metadata, name = entry.split(b"\t", 1)
        _mode, kind, sha = metadata.split()
        if kind == b"blob":
            result[name.decode("utf-8")] = sha.decode("ascii")
    return result


def blob_bytes(repo: Path, shas: list[str]) -> dict[str, bytes]:
    """Read Git objects in one batch, retaining exact original bytes."""
    unique = list(dict.fromkeys(shas))
    payload = ("\n".join(unique) + "\n").encode("ascii")
    raw = git(repo, "cat-file", "--batch", input_data=payload)
    pos = 0
    result = {}
    for requested in unique:
        end = raw.index(b"\n", pos)
        header = raw[pos:end].split()
        if len(header) != 3 or header[1] != b"blob":
            raise RuntimeError("Missing or non-blob Git object: " + requested)
        size = int(header[2])
        start = end + 1
        data = raw[start:start + size]
        if len(data) != size or raw[start + size:start + size + 1] != b"\n":
            raise RuntimeError("Malformed Git batch response: " + requested)
        actual = hashlib.sha1(b"blob " + str(size).encode("ascii") + b"\0" + data).hexdigest()
        if actual != requested or header[0].decode("ascii") != requested:
            raise RuntimeError("Git object hash mismatch: " + requested)
        result[requested] = data
        pos = start + size + 1
    if pos != len(raw):
        raise RuntimeError("Unexpected bytes after Git batch response")
    return result


def physical_lines(data: bytes) -> int:
    return data.count(b"\n") + int(bool(data) and not data.endswith(b"\n"))


def without_comments(text: str) -> str:
    """Remove nested Lean block comments and line comments, preserving lines.

    Only import statements in source headers are consumed below. No string
    literals occur in those headers. This is a static import parser, not Lean.
    """
    out = []
    depth = 0
    i = 0
    while i < len(text):
        pair = text[i:i + 2]
        if pair == "/-":
            depth += 1
            out.extend("  ")
            i += 2
        elif depth and pair == "-/":
            depth -= 1
            out.extend("  ")
            i += 2
        elif not depth and pair == "--":
            end = text.find("\n", i)
            if end < 0:
                break
            out.append("\n")
            i = end + 1
        else:
            out.append(text[i] if not depth or text[i] == "\n" else " ")
            i += 1
    return "".join(out)


def imports(data: bytes) -> list[str]:
    found = []
    for line in without_comments(data.decode("utf-8")).splitlines():
        line = line.strip()
        if not line or line == "prelude":
            continue
        match = re.fullmatch(r"(?:(?:public|private|meta)\s+)?import\s+(.+)", line)
        if not match:
            break
        found.extend(match.group(1).split())
    return found


def reachable(graph: dict[str, list[str]], root: str) -> set[str]:
    todo = [root]
    seen = set()
    while todo:
        module = todo.pop()
        if module not in graph or module in seen:
            continue
        seen.add(module)
        todo.extend(graph[module])
    return seen


def run(repo: Path, manifest_path: Path) -> dict:
    manifest = json.loads(manifest_path.read_text())
    base = manifest_path.parent
    proposal = json.loads((base / "proposal_manifest.json").read_text())
    anchors_doc = json.loads((base / "arithmetic_source_anchors.json").read_text())
    pin = manifest["commit"]
    resolved = git(repo, "rev-parse", "--verify", pin + "^{commit}").decode().strip()
    errors = []

    def check(ok: bool, message: str) -> None:
        if not ok:
            errors.append(message)

    check(resolved == pin, "Pinned commit did not resolve to its recorded object")
    check(proposal["commit"] == pin, "Proposal manifest pin differs")
    check(anchors_doc["commit"] == pin, "Arithmetic anchor pin differs")
    src = manifest["source_root"]
    prop = manifest["proposal_root"]
    tree = tracked(repo, pin, [src, prop, *manifest["context_paths"]])
    source_paths = sorted(p for p in tree if p.startswith(src + "/") and p.endswith(".lean"))
    tex_paths = sorted(p for p in tree if p.startswith(prop + "/") and p.endswith(".tex"))
    dirs = sorted({p[len(prop) + 1:].split("/", 1)[0]
                   for p in tree if p.startswith(prop + "/")})
    source_records = manifest["source_files"]
    context_records = manifest["context_files"]
    proposal_records = [f for d in proposal["directories"] for f in d["tex_files"]]
    check(source_paths == sorted(f["path"] for f in source_records), "Lean path inventory mismatch")
    check(tex_paths == sorted(f["path"] for f in proposal_records), "TeX path inventory mismatch")
    check(dirs == sorted(d["directory"] for d in proposal["directories"]), "Proposal directory inventory mismatch")
    all_records = source_records + context_records + proposal_records
    required_paths = sorted(set(source_paths + tex_paths + manifest["context_paths"]))
    missing = [p for p in required_paths if p not in tree]
    check(not missing, "Missing source/context paths: " + repr(missing))
    data = blob_bytes(repo, [tree[p] for p in required_paths if p in tree])
    by_path = {p: data[tree[p]] for p in required_paths if p in tree}
    hashes_checked = 0
    for rec in all_records:
        path = rec["path"]
        if path not in by_path:
            continue
        b = by_path[path]
        check(tree[path] == rec["git_blob"], "Git blob mismatch: " + path)
        check(hashlib.sha256(b).hexdigest() == rec["sha256"], "SHA256 mismatch: " + path)
        if "lines" in rec:
            check(physical_lines(b) == rec["lines"], "Physical line count mismatch: " + path)
        if "bytes" in rec:
            check(len(b) == rec["bytes"], "Byte count mismatch: " + path)
        hashes_checked += 1
    metrics = {
        "lean_modules": len(source_paths),
        "lean_physical_lines": sum(physical_lines(by_path[p]) for p in source_paths),
        "proposal_directories": len(dirs),
        "proposal_tex_files": len(tex_paths),
        "proposal_tex_bytes": sum(len(by_path[p]) for p in tex_paths),
    }
    check(metrics == manifest["expected_metrics"], "Source/proposal aggregate metrics mismatch")
    anchor_results = []
    for a in anchors_doc["anchors"] + manifest.get("additional_anchors", []):
        lines = by_path.get(a["path"], b"").decode("utf-8").splitlines()
        n = a["line"]
        ok = 1 <= n <= len(lines) and a["declaration_or_marker"] in lines[n - 1]
        check(ok, f"Anchor mismatch: {a['path']}:{n}: {a['declaration_or_marker']}")
        anchor_results.append({"path": a["path"], "line": n,
                               "marker": a["declaration_or_marker"], "pass": ok})
    graph = {}
    module_paths = {}
    for path in source_paths:
        module = path[len(src) + 1:-5].replace("/", ".")
        graph[module] = imports(by_path[path])
        module_paths[module] = path
    dependencies = {}
    for module, expected in manifest["dependency_checks"].items():
        actual = {
            "physical_lines": physical_lines(by_path[module_paths[module]]),
            "direct_importers": sorted(m for m, imported in graph.items() if module in imported),
            "local_imports": sorted(m for m in graph[module] if m in graph),
        }
        check(actual == expected, "Dependency/count mismatch: " + module)
        dependencies[module] = actual
    current = reachable(graph, "Main")
    edge = manifest["hypothetical_import_removal"]["edge"]
    graph_cut = {m: [i for i in imps if (m, i) != tuple(edge)] for m, imps in graph.items()}
    cut = reachable(graph_cut, "Main")
    lost = sorted(current - cut)
    lost_lines = sum(physical_lines(by_path[module_paths[m]]) for m in lost)
    graph_check = {
        "main_reachable_local_modules": len(current),
        "hypothetical_removed_edge": edge,
        "modules_no_longer_reachable": lost,
        "gross_physical_lines_no_longer_reachable": lost_lines,
        "remaining_primes_chain_reachable": all(m in cut for m in [
            "Lib.Analytic.Primes", "Lib.Analytic.PrimeNumberTheorem.ZeroFreeRegion",
            "Lib.Analytic.PrimeNumberTheorem.LFunctionGrowth"]),
        "scope": "Static imports only; not a valid patch, declaration dependency proof, or net saving.",
    }
    expected_cut = manifest["hypothetical_import_removal"]
    check(lost == expected_cut["modules_no_longer_reachable"], "Hypothetical graph cut differs")
    check(lost_lines == expected_cut["gross_physical_lines"], "Hypothetical graph line count differs")
    check(len(current) == 803, "Unexpected Main local module closure")
    check(graph_check["remaining_primes_chain_reachable"], "Retained prime-distribution chain absent")

    later = manifest["observed_later_commit"]
    try:
        git(repo, "cat-file", "-e", later + "^{commit}")
        scopes = manifest["later_comparison_scopes"]
        changed_raw = git(repo, "diff", "--name-only", "-z", pin, later, "--", *scopes)
        changed = [x.decode("utf-8") for x in changed_raw.split(b"\0") if x]
        later_check = {
            "status": "unchanged" if not changed else "changed",
            "observed_later_commit": later, "scopes": scopes, "changed_paths": changed,
            "read_only": True, "network_fetch_performed": False,
            "claims_current_remote_head": False,
        }
        check(not changed, "Observed later commit changes an audited comparison scope")
    except RuntimeError:
        later_check = {"status": "object_not_available_locally", "observed_later_commit": later,
                       "required_for_pinned_verification": False,
                       "network_fetch_performed": False, "claims_current_remote_head": False}
    return {
        "status": "pass" if not errors else "fail",
        "checked_at_utc": datetime.now(timezone.utc).isoformat(),
        "repository": manifest["repository"], "commit": pin,
        "scope": "Read-only source identities, counts, anchors, static imports, and scoped revision comparison.",
        "lean_compilation_or_kernel_validation_performed": False,
        "new_mathematical_proofs_validated_by_this_script": False,
        "hash_records_checked": hashes_checked, "metrics": metrics,
        "anchors_checked": len(anchor_results), "anchor_results": anchor_results,
        "dependency_checks": dependencies, "import_graph_check": graph_check,
        "later_commit_check": later_check, "errors": errors,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo", type=Path, help="Local ProveIt Git repository")
    parser.add_argument("--output", type=Path, help="Write the complete JSON result here")
    parser.add_argument("--manifest", type=Path,
                        default=Path(__file__).resolve().parents[1] / "audit/source_manifest.json")
    args = parser.parse_args()
    try:
        result = run(args.repo.resolve(), args.manifest.resolve())
    except (RuntimeError, OSError, ValueError, KeyError) as exc:
        result = {"status": "error", "error": str(exc),
                  "lean_compilation_or_kernel_validation_performed": False}
    rendered = json.dumps(result, indent=2, ensure_ascii=False) + "\n"
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(rendered)
        summary = {k: result[k] for k in ["status", "commit", "hash_records_checked", "metrics",
                   "anchors_checked", "later_commit_check", "errors", "error"] if k in result}
        print(json.dumps(summary, indent=2))
    else:
        print(rendered, end="")
    return 0 if result["status"] == "pass" else 1


if __name__ == "__main__":
    sys.exit(main())
