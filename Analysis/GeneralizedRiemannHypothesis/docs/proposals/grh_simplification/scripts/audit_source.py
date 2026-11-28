#!/usr/bin/env python3
"""Reproduce the pinned source inventory from Git objects or a text snapshot.

This is a textual audit, not a Lean elaborator or proof dependency checker.
Nothing is fetched, edited, or installed by this script.

Usage:
  python scripts/audit_source.py --repository /path/to/ProveIt
  python scripts/audit_source.py --snapshot /path/containing/Analysis
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

PACKAGE = Path(__file__).resolve().parents[1]
MANIFEST = PACKAGE / "evidence" / "source_manifest.json"
SRC = "Analysis/GeneralizedRiemannHypothesis/Lean/grh/src/"
PROPOSALS = "Analysis/GeneralizedRiemannHypothesis/docs/proposals/"
DECLARATIONS = [
    "trace_restrict_ne_zero",
    "eq_zero_of_pow_apply_eq_zero_of_mem_maxGenEigenspace",
    "trace_mul_mul_eq_of_mul_eq_mul",
    "exists_pow_sub_smul_mul_eq_zero_of_commute",
    "exists_eigenvector_mem_range_of_commute",
    "apply_mem_iInf_maxGenEigenspace_of_commute",
    "apply_mem_inf_iInf_maxGenEigenspace_of_commute_restrict",
    "trace_restrict_iInf_maxGenEigenspace_ne_zero",
    "traceIdentityMultipliers",
    "mk_mul_mem_traceIdentityMultipliers",
    "zero_sub_mul_mem_traceIdentityMultipliers",
    "exists_eigenvector_and_forall_eigenvalue_eq",
    "exists_eigenvector_of_trace_mul_eq",
    "exists_eigenvector_of_trace_identity",
    "exists_eigenvector_of_functional",
    "exists_words_comb_eq_zero",
    "exists_eigenvector_of_commute",
    "eigenvector_of_pow_adjoint",
]


def git_blobs(repository, manifest):
    env = dict(os.environ)
    env["GIT_TERMINAL_PROMPT"] = "0"
    env["GIT_NO_LAZY_FETCH"] = "1"
    commit = manifest["commit"]
    tree = subprocess.run(
        ["git", "-C", str(repository), "ls-tree", "-r", "-z", commit],
        check=True, capture_output=True, env=env, timeout=60
    ).stdout
    lookup = {}
    for record in tree.split(b"\0"):
        if not record:
            continue
        metadata, name = record.split(b"\t", 1)
        _, kind, object_id = metadata.split()
        if kind == b"blob":
            lookup[name.decode()] = object_id.decode()
    for record in manifest["files"]:
        if lookup.get(record["path"]) != record["git_blob_sha1"]:
            raise ValueError("Commit/tree mismatch: " + record["path"])
    requested = [record["git_blob_sha1"] for record in manifest["files"]]
    raw = subprocess.run(
        ["git", "-C", str(repository), "cat-file", "--batch"],
        input=("\n".join(requested) + "\n").encode(),
        check=True, capture_output=True, env=env, timeout=60
    ).stdout
    offset = 0
    result = {}
    for record, requested_id in zip(manifest["files"], requested):
        end = raw.index(b"\n", offset)
        fields = raw[offset:end].split()
        if len(fields) != 3 or fields[1] != b"blob":
            raise ValueError("Object unavailable locally: " + requested_id)
        if fields[0].decode() != requested_id:
            raise ValueError("Unexpected Git batch order")
        size = int(fields[2])
        data = raw[end + 1:end + 1 + size]
        offset = end + 2 + size
        result[record["path"]] = data
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--repository", type=Path)
    group.add_argument("--snapshot", type=Path)
    parser.add_argument("--output", type=Path,
                        default=PACKAGE / "checks" / "source_audit.json")
    args = parser.parse_args()
    manifest = json.loads(MANIFEST.read_text())
    if args.repository:
        blobs = git_blobs(args.repository, manifest)
    else:
        blobs = {r["path"]: (args.snapshot / r["path"]).read_bytes()
                 for r in manifest["files"]}
    for record in manifest["files"]:
        data = blobs[record["path"]]
        blob_hash = hashlib.sha1(
            b"blob " + str(len(data)).encode() + b"\0" + data
        ).hexdigest()
        assert blob_hash == record["git_blob_sha1"], record["path"]
        assert hashlib.sha256(data).hexdigest() == record["sha256"], record["path"]
    lean = {p: data.decode("utf-8") for p, data in blobs.items()
            if p.startswith(SRC) and p.endswith(".lean")}
    folders = sorted({p[len(PROPOSALS):].split("/")[0] for p in blobs
                      if p.startswith(PROPOSALS)})
    consumers = {}
    own_file = SRC + "Lib/General/LinearAlgebra/Eigenvalues.lean"
    for declaration in DECLARATIONS:
        pattern = re.compile(r"(?<![A-Za-z0-9_'])" + re.escape(declaration)
                             + r"(?![A-Za-z0-9_'])")
        hits = []
        for path, source in lean.items():
            if path == own_file:
                continue
            for line, text in enumerate(source.splitlines(), 1):
                if pattern.search(text):
                    hits.append({"path": path[len(SRC):], "line": line,
                                 "text": text.strip()})
        consumers[declaration] = hits
    result = {
        "commit": manifest["commit"],
        "status": "PASS",
        "verified_text_files": len(blobs),
        "lean_src_files": len(lean),
        "lean_src_physical_lines": sum(len(t.splitlines()) for t in lean.values()),
        "current_proposal_folders": folders,
        "consumer_note": "Textual occurrences, including comments; not kernel dependencies.",
        "external_occurrences": consumers,
    }
    assert result["lean_src_files"] == 803
    assert result["lean_src_physical_lines"] == 475310
    assert len(folders) == 17
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({k: result[k] for k in
                      ["status", "verified_text_files", "lean_src_files",
                       "lean_src_physical_lines"]}, indent=2))
    print("Saved " + str(args.output))


if __name__ == "__main__":
    main()
