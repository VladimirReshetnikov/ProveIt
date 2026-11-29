#!/usr/bin/env python3
"""Recheck the reviewed file bytes in a ProveIt checkout, without network access."""

import argparse
import hashlib
import json
from pathlib import Path, PurePosixPath
import sys


def load_manifest(path):
    manifest = json.loads(Path(path).read_text(encoding="utf-8"))
    if manifest.get("schema_version") != 1:
        raise ValueError("Unsupported sources.json schema")
    if len(manifest["files"]) != manifest["coverage"]["verified_files"]:
        raise ValueError("The manifest's verified-file count is inconsistent")
    return manifest


def file_path(repo_root, relative):
    path = PurePosixPath(relative)
    if path.is_absolute() or ".." in path.parts:
        raise ValueError(f"Unsafe repository-relative path: {relative}")
    return Path(repo_root).joinpath(*path.parts)


def git_blob_sha1(data):
    header = f"blob {len(data)}\0".encode("ascii")
    return hashlib.sha1(header + data).hexdigest()


def verify(repo_root, manifest, include_omitted=False):
    expected = dict(manifest["files"])
    if include_omitted:
        expected.update(
            (item["path"], item["git_blob_sha1"])
            for item in manifest["omitted_pdfs"]
        )
    missing, mismatched, errors = [], [], []
    matched = 0
    for relative, wanted in sorted(expected.items()):
        try:
            path = file_path(repo_root, relative)
            if path.is_symlink():
                # Every reviewed target has Git mode 100644, not a symlink.
                errors.append({"path": relative, "error": "unexpected symlink"})
                continue
            data = path.read_bytes()
        except FileNotFoundError:
            missing.append(relative)
            continue
        except (OSError, ValueError) as exc:
            errors.append({"path": relative, "error": str(exc)})
            continue
        actual = git_blob_sha1(data)
        if actual == wanted:
            matched += 1
        else:
            mismatched.append({
                "path": relative,
                "expected_git_blob_sha1": wanted,
                "actual_git_blob_sha1": actual,
            })
    return {
        "commit": manifest["commit"],
        "expected_files": len(expected),
        "matched_files": matched,
        "missing_files": missing,
        "mismatched_files": mismatched,
        "read_errors": errors,
        "omitted_at_review": len(manifest["omitted_pdfs"]),
        "omitted_pdfs_included_in_this_check": include_omitted,
        "success": matched == len(expected),
        "meaning": (
            "Content identity for the listed paths only. This does not verify "
            "the whole repository, its checkout metadata, a Lean build, or "
            "mathematical correctness."
        ),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo_root", type=Path,
                        help="root of a full ProveIt checkout")
    parser.add_argument("--manifest", type=Path,
                        default=Path(__file__).resolve().parent.parent / "evidence/sources.json")
    parser.add_argument("--include-omitted", action="store_true",
                        help="also check the three PDFs absent from the review mirror")
    parser.add_argument("--json", action="store_true",
                        help="print the complete machine-readable result")
    args = parser.parse_args()
    try:
        result = verify(args.repo_root, load_manifest(args.manifest),
                        args.include_omitted)
    except (OSError, ValueError, KeyError) as exc:
        parser.error(str(exc))
    if args.json:
        print(json.dumps(result, indent=2))
    else:
        print(f"Pinned commit: {result['commit']}")
        print(f"Matched: {result['matched_files']}/{result['expected_files']} files")
        print(f"Missing: {len(result['missing_files'])}; "
              f"mismatched: {len(result['mismatched_files'])}; "
              f"read errors: {len(result['read_errors'])}")
        if not args.include_omitted:
            print("Three PDF omissions from the review are listed separately "
                  "and excluded from this check.")
        for key in ("missing_files", "mismatched_files", "read_errors"):
            for item in result[key][:20]:
                print(f"{key}: {item}")
            if len(result[key]) > 20:
                print(f"Use --json for all {len(result[key])} {key} entries.")
        print(result["meaning"])
    return 0 if result["success"] else 1


if __name__ == "__main__":
    sys.exit(main())
