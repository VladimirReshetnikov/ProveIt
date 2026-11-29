"""Read-only measurement of candidate replacement sections at the pinned source.

This is a gross inventory, not a claimed deletion or net saving.
"""
from pathlib import Path
import argparse
import hashlib
import json
import subprocess

PIN = 'f5113b0d7c580651d0850da55758e235e3ab696b'
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('repository', type=Path, help='ProveIt checkout at the pinned commit')
parser.add_argument('--output', type=Path, default=Path('kernel_projector_metrics.json'))
args = parser.parse_args()
repo = args.repository.resolve()
commit = subprocess.check_output(['git', '-C', str(repo), 'rev-parse', 'HEAD'], text=True).strip()
if commit != PIN:
    raise SystemExit(f'Expected {PIN}; checkout is at {commit}')
ROOT = repo / 'Analysis/GeneralizedRiemannHypothesis/Lean/grh/src'
OUT = args.output
ITEMS = [
 ('New/Spanning/MainTerm/BadTypes.lean', 42, 95, 'Allowed-polynomial complement count', 'candidate_replacement_after_target_bridge'),
 ('New/Spanning/MainTerm/BadTypes.lean', 132, 156, 'Allowed-polynomial weighted lower bound', 'candidate_replacement_after_target_bridge'),
 ('New/Spanning/MainTerm/BadTypes.lean', 199, 219, 'Tuple coefficient lower bound from generic Green degrees', 'candidate_replacement_after_target_bridge'),
 ('New/Spanning/MainTerm/BadTypes.lean', 221, 272, 'Good-tuple weighted union bound', 'candidate_replacement_after_target_bridge'),
 ('New/Spanning/MainTerm/BadTypes.lean', 97, 130, 'Primitive-polynomial count', 'retained_or_existing_order_tests'),
 ('New/Spanning/MainTerm/BadTypes.lean', 158, 197, 'Primitive weighted failure bound', 'retained_or_existing_order_tests'),
 ('New/UpperBound/Objects/LabelsAndIndexTypes.lean', 141, 153, 'Good tuple definition and membership', 'rewrite_not_delete'),
 ('New/UpperBound/Objects/LabelsAndIndexTypes.lean', 341, 374, 'Good tuple family and e0 definition', 'rewrite_not_delete'),
 ('New/UpperBound/Objects/LabelsAndIndexTypes.lean', 390, 419, 'Centrality and hyperplane annihilation', 'rewrite_not_delete'),
 ('New/Spanning/SecondMoment/SpanningTheorem.lean', 181, 216, 'Per-prime projector and factorization', 'rewrite_not_delete'),
 ('New/Spanning/SecondMoment/SpanningTheorem.lean', 218, 237, 'Per-prime mass consumer', 'rewrite_not_delete'),
 ('Lib/LocalGL/Green/TauFunctions.lean', 655, 672, 'Elementary degree product inequality', 'not_retirable_without_dependency_work'),
 ('Lib/LocalGL/Green/TauFunctions.lean', 765, 793, 'Generic label degree bounds', 'retained_degree_positivity_use'),
]

def strip_comments(s):
    out=[]; i=0; depth=0; string=False
    while i<len(s):
        if depth:
            if s.startswith('/-',i): depth+=1; i+=2
            elif s.startswith('-/',i): depth-=1; i+=2
            else:
                if s[i]=='\n': out.append('\n')
                i+=1
        elif not string and s.startswith('/-',i): depth=1; i+=2
        elif not string and s.startswith('--',i):
            j=s.find('\n',i); i=len(s) if j<0 else j
        else:
            c=s[i]; out.append(c); i+=1
            if c=='"' and (i<2 or s[i-2]!='\\'): string=not string
    return ''.join(out)

rows=[]
for rel,a,b,label,status in ITEMS:
    p=ROOT/rel; raw=p.read_bytes(); lines=raw.decode().splitlines()
    section='\n'.join(lines[a-1:b])+'\n'
    code_lines=sum(bool(s.strip()) for s in strip_comments(section).splitlines())
    rows.append(dict(path=rel,start=a,end=b,physical_lines=b-a+1,nonblank_noncomment_lines=code_lines,label=label,status=status,source_sha256=hashlib.sha256(raw).hexdigest()))

result=dict(commit=PIN,claim='Gross source spans only. No integrated Lean implementation and no net deletion certified.',items=rows)
result['candidate_badtypes_physical_lines']=sum(x['physical_lines'] for x in rows if x['status']=='candidate_replacement_after_target_bridge')
result['candidate_badtypes_nonblank_noncomment_lines']=sum(x['nonblank_noncomment_lines'] for x in rows if x['status']=='candidate_replacement_after_target_bridge')
OUT.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items() if k != 'items'},indent=2))
