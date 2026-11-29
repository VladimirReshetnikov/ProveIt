#!/usr/bin/env python3
"""Audit the unitary Hilbert 90 target in a checkout of ProveIt at the stated pin."""
import argparse
from collections import deque
from hashlib import sha256
import json
from pathlib import Path
import re

PIN="666230aaf3f280e9ad5ecb6e81fb88de834e47b3"
parser=argparse.ArgumentParser()
parser.add_argument("repository",type=Path)
args=parser.parse_args()
base=args.repository/"Analysis/GeneralizedRiemannHypothesis"
src=base/"Lean/grh/src"
target="Lib.GaloisRep.Hilbert90.UnitaryGroups"
def module_path(root,module):
    return root/Path(*module.split(".")).with_suffix(".lean")
def key(p,root):
    return ".".join(p.relative_to(root).with_suffix("").parts)
def imports(p):
    return re.findall(r"^import ([\w.]+)",p.read_text(),re.M)
files=sorted(src.rglob("*.lean"))
import_map={key(p,src):imports(p) for p in files}
def path_to(term):
    work=deque([["Main"]]);seen={"Main"}
    while work:
        chain=work.popleft()
        if chain[-1]==term:
            return chain
        for child in import_map.get(chain[-1],[]):
            if child not in seen:
                seen.add(child)
                work.append(chain+[child])
    raise ValueError(term)
p=module_path(src,target)
ls=p.read_text().splitlines()
ranges=[(64,74),(104,115),(120,135),(139,164),(171,243),(270,340)]
def stripped_lines(text):
    # Lean nested block and end-of-line comments are excluded from line counts.
    level=0
    out=[]
    for line in text:
        i=0;acc=""
        while i<len(line):
            if line[i:i+2]=="/-":
                level+=1;i+=2;continue
            if level and line[i:i+2]=="-/":
                level-=1;i+=2;continue
            if not level and line[i:i+2]=="--": break
            if not level:acc+=line[i]
            i+=1
        out.append(acc)
    return out
code=stripped_lines(ls)
code_ranges=[dict(start=a,end=b,physical=b-a+1,code=sum(bool(x.strip()) for x in code[a-1:b])) for a,b in ranges]
fragments=['aeval_X_mul_neg_pow_eq_of_mul_one_add_smul_pow_eq','dvd_map_comp_X_mul_neg_pow_of_charpoly_eq',
           'commute_of_forall_mk_eq','sq_eq_one_of_forall_mk_eq','exists_fixed_isUnit_pow_mul_one_add_mul_eq_pow',
           'exists_isTwistedRoot_of_charpoly_eq','exists_fixed_orthonormal_frame','unitary_hilbert90_at_level',
           'charpoly_map_eq_self_of_smul_sub_one','exists_twisted_root_of_smul_sub_one',
           'exists_isNormRoot_and_mem_of_mem','star_smul_sub_one_mul_one_add_smul_eq_neg']
refs={name:[] for name in fragments}
for f in files:
    contents=f.read_text()
    if not any(name in contents for name in fragments):continue
    for lineno,line in enumerate(stripped_lines(contents.splitlines()),1):
        for name in fragments:
            if re.search(r"\b"+name+r"\b",line):
                refs[name].append(dict(module=key(f,src),line=lineno))
props=base/"docs/proposals"
search_tokens=r'Hilbert.{0,8}90|IsTwistedRoot|CongruenceLevelMatching|UnitaryGroups|reciprocal quadratic|quadratic cover'
hits={}
for d in sorted(props.iterdir()):
    hits[d.name]=[]
    for f in sorted(d.rglob("*")):
        if f.suffix.lower() not in {'.tex','.md','.txt','.tsv'}:continue
        for i,line in enumerate(f.read_text(errors="replace").splitlines(),1):
            if re.search(search_tokens,line,re.I):
                hits[d.name].append([str(f.relative_to(d)),i,line.strip()[:180]])
print(json.dumps(dict(expected_git_commit=PIN,target_sha256=sha256(p.read_bytes()).hexdigest(),
    affected_ranges=code_ranges,physical_total=sum(r['physical'] for r in code_ranges),
    code_total=sum(r['code'] for r in code_ranges),shortest_import_path=path_to(target),
    additional_congruence_module='Lib.GaloisRep.BaseChange.CongruenceLevelMatching',
    additional_congruence_scope=[dict(start=52,end=65,role='tau-stability helper bypassed by orbit product'),
    dict(start=158,end=162,role='source matrix star compatibility proof bypassed by universal cover')],
    matching_import_path=path_to("Lib.GaloisRep.BaseChange.CongruenceLevelMatching"),
    declaration_occurrences=refs,proposal_prose_named_target_matches=hits,search_pattern=search_tokens),
    indent=2))
