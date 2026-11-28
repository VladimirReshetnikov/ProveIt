"""Audit the comparison pin, proposal trees and import paths from the theorem module."""
from pathlib import Path
import re, json, sys, subprocess
from collections import deque
from functools import cache

repo = Path(sys.argv[1]).resolve()
pin = '82d756a44de7a44a0a1a14ce974856bad9a1a835'
base = 'Analysis/GeneralizedRiemannHypothesis'
src = f'{base}/Lean/grh/src/'
def git(*args):
    return subprocess.check_output(['git','-C',str(repo),*args],text=True).rstrip('\n')

sources = git('ls-tree','-r','--name-only',pin,'--',src).splitlines()
modules = {p[len(src):-5].replace('/','.'):p for p in sources if p.endswith('.lean')}
def path_to(parents, target):
    path = [target]
    while parents[path[-1]] is not None:
        path.append(parents[path[-1]])
    return list(reversed(path))

# Read from the named Git object, independent of working-tree edits.
@cache
def source(name):
    return git('show',pin+':'+modules[name])
targets = ['Lib.DiscreteSeries.Character.OpenOrbitIntegral',
           'Lib.General.Algebra.SharpMinors','Lib.CM.FiniteLattices']
q = deque(['Main'])
parents = {'Main':None}
while q and any(x not in parents for x in targets):
    name = q.popleft()
    for child in re.findall(r'^import\s+(\S+)',source(name),re.M):
        if child in modules and child not in parents:
            q.append(child)
            parents[child] = name

paths = {n:path_to(parents,n) for n in targets}
evidence = {}
for n in targets:
    p = modules[n]
    evidence[n] = {'blob':git('rev-parse',pin+':'+p),
                   'physical_lines':len(source(n).splitlines()),'import_path_from_Main':paths[n]}
proposals = {line.split('\t')[1]:line.split()[2] for line in
             git('ls-tree',pin+':'+base+'/docs/proposals').splitlines()}
print(json.dumps({'commit':pin,'modules':evidence,'proposal_trees':proposals},indent=2))
