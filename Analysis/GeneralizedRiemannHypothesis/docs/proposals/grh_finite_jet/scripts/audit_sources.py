#!/usr/bin/env python3
"""Reproduce snapshot metrics and the lexical dependency checks in the report.

This is a source audit, not a Lean elaborator, axiom checker, or kernel check.
Run against a checkout of the exact commit named below. It does not modify it.
"""
from __future__ import annotations
import argparse
import hashlib
import json
import re
import subprocess
from pathlib import Path

PIN = "76ce887a3a010b572d8b4c00cc99f3ecbd3ec2bf"
BASE = Path("Analysis/GeneralizedRiemannHypothesis/Lean/grh/src")
PROPOSALS = Path("Analysis/GeneralizedRiemannHypothesis/docs/proposals")


def strip_comments(text: str) -> str:
    """Remove nested Lean block comments and line comments; retain newlines.

    Double-quoted strings are retained. This suffices for import/line metrics;
    it is not a complete Lean lexer and must not be used as a security audit.
    """
    out, pos, depth, in_string = [], 0, 0, False
    while pos < len(text):
        ch = text[pos]
        pair = text[pos:pos + 2]
        if depth:
            if pair == "/-":
                depth += 1
                out.extend("  ")
                pos += 2
            elif pair == "-/":
                depth -= 1
                out.extend("  ")
                pos += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                pos += 1
        elif in_string:
            out.append(ch)
            pos += 1
            if ch == "\\" and pos < len(text):
                out.append(text[pos])
                pos += 1
            elif ch == '"':
                in_string = False
        elif pair == "/-":
            depth = 1
            out.extend("  ")
            pos += 2
        elif pair == "--":
            end = text.find("\n", pos)
            if end == -1:
                end = len(text)
            out.extend(" " * (end - pos))
            pos = end
        else:
            out.append(ch)
            pos += 1
            if ch == '"':
                in_string = True
    if depth:
        raise ValueError("Unclosed block comment")
    return "".join(out)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository", type=Path)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    root = args.repository.resolve()
    sha = subprocess.check_output(
        ["git", "rev-parse", "HEAD"], cwd=root, text=True).strip()
    if sha != PIN:
        raise SystemExit(f"Expected {PIN}; found {sha}. No snapshot mixing allowed.")
    src = root / BASE
    modules, imports, stripped = {}, {}, {}
    for path in sorted(src.rglob("*.lean")):
        raw = path.read_bytes()
        text = raw.decode("utf-8")
        code = strip_comments(text)
        module = ".".join(path.relative_to(src).with_suffix("").parts)
        modules[module] = {
            "path": str(path.relative_to(root)),
            "sha256": hashlib.sha256(raw).hexdigest(),
            "bytes": len(raw),
            "physical_lines": len(text.splitlines()),
            "nonblank_noncomment_lines": sum(bool(x.strip()) for x in code.splitlines()),
        }
        imports[module] = re.findall(r"(?m)^\s*(?:public\s+)?import\s+([^\s]+)", code)
        stripped[module] = code

    def closure(start: str) -> set[str]:
        seen, todo = set(), [start]
        while todo:
            name = todo.pop()
            if name in seen or name not in modules:
                continue
            seen.add(name)
            todo.extend(imports[name])
        return seen

    main_closure = closure("Main")
    targets = [
        "Lib.Analytic.PrimeNumberTheorem.Tauberian",
        "Lib.Analytic.PrimeNumberTheorem.ZeroFreeRegion",
        "Lib.Analytic.Primes",
        "New.Reduction.Zeros.PrimeNumberTheorem",
        "New.Reduction.Zeros.PrimeError",
        "New.Reduction.OneSidedBound",
        "New.Reduction.Data.Existence",
        "New.Reduction.MainInequality",
    ]
    names = [
        "sum_vonMangoldt_div_le", "primeRemainder_eq_sum_posPart",
        "LSeries_lambdaKResidueClass_eq_add_logDerivMean",
        "analyticAt_logDerivMean_of_one_le_re", "ofReal_re_logDerivMean_one",
        "integral_primeRemainder", "exists_isSparse_of_ranks",
        "IsLargeScale", "exists_eventually_isLargeScale",
        "exists_isAdmissibleData", "eventually_exists_data",
        "star_inequality", "totalRemainder_eq", "primeRemainder_le",
        "eventually_abs_le_inv_pow_of_transform", "eventually_abs_primeRemainder_le",
        "eventually_abs_primeRemainder_exp_le", "eventually_norm_logDerivMean_div_le",
        "tendsto_primeRemainder",
    ]
    references = {}
    for name in names:
        references[name] = {}
        pattern = re.compile(r"(?<![\w])" + re.escape(name) + r"(?![\w])")
        for module, code in stripped.items():
            hits = [i for i, line in enumerate(code.splitlines(), 1) if pattern.search(line)]
            if hits:
                references[name][module] = hits

    proposal_folders = sorted(p.name for p in (root / PROPOSALS).iterdir() if p.is_dir())
    tauberian_direct_importers = sorted(
        m for m, deps in imports.items()
        if "Lib.Analytic.PrimeNumberTheorem.Tauberian" in deps)
    total = lambda key, names: sum(modules[m][key] for m in names)
    result = {
        "repository": "VladimirReshetnikov/ProveIt",
        "commit": sha,
        "method": "Nested-comment-aware lexical scan; no elaboration or kernel check.",
        "total": {
            "lean_files": len(modules),
            "physical_lines": total("physical_lines", modules),
            "nonblank_noncomment_lines": total("nonblank_noncomment_lines", modules),
        },
        "Main_local_import_closure": {
            "modules": len(main_closure),
            "physical_lines": total("physical_lines", main_closure),
            "nonblank_noncomment_lines": total("nonblank_noncomment_lines", main_closure),
            "note": "Module-import closure, not elaborated declaration dependency closure.",
        },
        "target_modules": {m: modules[m] for m in targets},
        "tauberian_direct_importers": tauberian_direct_importers,
        "references_without_comments": references,
        "proposal_folders": proposal_folders,
        "modules": modules,
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(result, indent=2, ensure_ascii=False) + "\n")
    print(json.dumps({k: result[k] for k in
                     ["commit", "total", "Main_local_import_closure", "tauberian_direct_importers"]},
                     indent=2))


if __name__ == "__main__":
    main()
