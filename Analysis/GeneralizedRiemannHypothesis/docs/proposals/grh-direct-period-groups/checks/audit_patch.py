"""Check patch applicability and count source lines on the pinned commit, without modifying it."""
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from audit_stationary import PIN, PROJECT, git, strip_lean_comments

ROOT = Path(sys.argv[1]).resolve()
HERE = Path(__file__).resolve().parent
PATCH = HERE.parent / 'formal' / 'direct-period-groups.patch'
if git(ROOT, 'rev-parse', 'HEAD') != PIN:
    raise SystemExit('Use the pinned revision '+PIN)
entries = subprocess.check_output(['git','-C',str(ROOT),'apply','--numstat',str(PATCH)],text=True).splitlines()

def measure(path):
    source = path.read_text()
    code = strip_lean_comments(source)
    return {'physical':len(source.splitlines()), 'code':sum(bool(x.strip()) for x in code.splitlines())}

result = {}
with tempfile.TemporaryDirectory() as work:
    work = Path(work)
    for line in entries:
        added, removed, relative = line.split('\t',2)
        path = work / relative
        path.parent.mkdir(parents=True,exist_ok=True)
        path.write_bytes(subprocess.check_output(['git','-C',str(ROOT),'show',f'{PIN}:{relative}']))
        result[relative] = {'before':measure(path), 'added':int(added), 'removed':int(removed)}
    for args in (['--check'],[]):
        subprocess.run(['git','apply',*args,str(PATCH)],cwd=work,check=True)
    for relative,entry in result.items():
        entry['after'] = measure(work / relative)
        assert entry['after']['physical'] - entry['before']['physical'] == entry['added']-entry['removed']

proposals = ROOT / PROJECT / 'docs/proposals'
concepts = re.compile(r'positiongroup|period.lower.bound.of.surjective|islaplacedatum|stationaryposition|stationary position|lowersflag|resolvent',re.I)
hits = {}
for path in sorted(proposals.rglob('*')):
    if path.suffix not in {'.tex','.md','.lean'}: continue
    lines = [i for i,line in enumerate(path.read_text().splitlines(),1) if concepts.search(line)]
    if lines: hits[str(path.relative_to(proposals))]=lines
print(json.dumps({'pin':PIN,'patch':result,'text_search_hits':hits},indent=2))
