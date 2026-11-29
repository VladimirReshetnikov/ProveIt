#!/usr/bin/env python3
"""Summarize the in-tree source footprint and compare proposal prose for the duality refactor."""
import argparse
from collections import deque
from hashlib import sha1
import json
from pathlib import Path
import re

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("checkout", type=Path, help="Root of a ProveIt checkout")
args = parser.parse_args()
base = args.checkout / "Analysis" / "GeneralizedRiemannHypothesis"
project = base / "Lean" / "grh"
source = project / "src"
all_files = sorted(project.rglob("*.lean"))
all_files = [p for p in all_files if ".lake" not in p.relative_to(project).parts]
target = source / "Lib" / "GLn" / "Dual.lean"
proposals = base / "docs" / "proposals"

def blob(p):
    data = p.read_bytes()
    return sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

def relative(p):
    return p.relative_to(base).as_posix()

def identifiers(line):
    return set(re.findall(r"[\w']+", line))

names = """sign_mul_det_complementary_minor exists_squarePart_eq diagramWeight_zero_eq_sum_min_mul
map_intCast_mul complementary_columns_symm prod_columns_eq_prod_complementary columnComplement
range_columnComplement columnComplement_injective exists_sign_minor_columnComplement fillingComplement
fillingComplement_apply fillingComplement_bijective exists_star_matrix exists_int_duality_matrix
IsDualIsometry exists_isDualIsometry exists_dual_isometry exists_weylGram_mul_eq_hookNumber_dual_smul
exists_toPoly_eq_hookNumber_dual_smul""".split()
external = {name: [] for name in names}
internal = {name: [] for name in names}
imports = {}
for f in all_files:
    text = f.read_text()
    if f.is_relative_to(source):
        module = ".".join(f.relative_to(source).with_suffix("").parts)
        imports[module] = re.findall(r"^import\s+(\S+)", text, flags=re.M)
    # This lexical inventory deliberately includes mentions in source comments.
    for line, body in enumerate(text.splitlines(), 1):
        hits = identifiers(body).intersection(names)
        for word in hits:
            if f == target:
                internal[word].append(line)
            else:
                external[word].append([relative(f), line])

def chain(a, b):
    todo, seen = deque([[a]]), {a}
    while todo:
        path = todo.popleft()
        if path[-1] == b:
            return path
        for item in imports.get(path[-1], []):
            if item not in seen:
                seen.add(item)
                todo.append(path + [item])
    return None

markers = ("exists_isDualIsometry", "exists_int_duality_matrix", "fillingComplement",
           "exists_star_matrix", "coord_mem_of_coeff_mem")
texts = sorted(p for p in proposals.rglob("*") if p.suffix in {".tex", ".md", ".txt"})
catalogue = {}
for d in sorted(p for p in proposals.iterdir() if p.is_dir()):
    group = [p for p in texts if p.is_relative_to(d)]
    matches = {term: [p.relative_to(proposals).as_posix() for p in group
                      if term in p.read_text()] for term in markers}
    catalogue[d.name] = {"prose_and_text_evidence": {p.relative_to(d).as_posix(): blob(p)
                          for p in group}, "source_identifier_matches": matches}

def main_targets():
    dual = "Lib.GLn.Dual"
    return {"entrypoint_to_target": chain("Main", dual),
            "principal_minor": chain(dual, "Lib.General.LinearAlgebra.HermitianMatrices"),
            "weyl_kernel": chain(dual, "Lib.GLn.SchurModule.WeylKernel"),
            "integral_coordinates": chain(dual, "Lib.GLn.SchurModule.SchurMatrix")}

regions = [(78, 105, "General signed complementary minor; reusable but no other textual use."),
           (141, 383, "Column reindexing, complements, signs, tensor witness and its restriction."),
           (417, 458, "Existing public theorem proof body, including useful assembly to retain.")]
print(json.dumps({"target": relative(target), "target_git_blob": blob(target),
                  "all_checked_lean_files": len(all_files), "src_lean_files": len(imports),
                  "target_source_regions": [{"first": a, "last": b, "physical_lines": b-a+1,
                                             "description": c} for a,b,c in regions],
                  "imports": main_targets(), "tokens_in_other_files": external,
                  "tokens_in_target_file": internal, "proposals": catalogue},
                 indent=2, ensure_ascii=False))
