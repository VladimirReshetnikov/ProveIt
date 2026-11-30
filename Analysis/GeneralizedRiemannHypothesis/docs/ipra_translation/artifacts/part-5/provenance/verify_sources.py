#!/usr/bin/env python3
"""Check included bytes, historical pins, and optionally the immutable ProveIt tree."""
import argparse
import csv
import hashlib
import json
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
BUNDLE = HERE.parent

def records(name):
    with (HERE/name).open(newline='') as source:
        return list(csv.DictReader(source, delimiter='\t'))

def blob(data):
    return hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()

def require(ok, detail):
    if not ok:
        raise ValueError(detail)

def imports(source):
    """Strip nested Lean block comments and collect header import directives."""
    depth = end = 0
    chunks = []
    for match in re.finditer('/-|-/', source):
        if match.group() == '/-':
            if not depth:
                chunks.append(source[end:match.start()])
            depth += 1
        elif depth:
            depth -= 1
            if not depth:
                end = match.end()
    if not depth:
        chunks.append(source[end:])
    result = []
    for line in ''.join(chunks).splitlines():
        match = re.match(r'^(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?(.*)$', line.strip())
        if match:
            result.extend(match.group(1).split('--')[0].split())
    return result

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('checkout', type=Path, nargs='?', help='optional path to a Git checkout containing the pinned commit')
    args = parser.parse_args()
    revision = json.loads((HERE/'revision.json').read_text())
    index = records('source_index.tsv')
    edges = records('analytic_imports.tsv')
    declarations = records('source_declarations.tsv')
    historical = json.loads((HERE/'endpoint-pin.json').read_text())
    integrated = json.loads((BUNDLE/'integration/pins.json').read_text())
    need = {}
    included = set()
    for row in [*index,*edges,*declarations]:
        path, sha = row['source_path'], row['git_blob']
        require(re.fullmatch('[a-f0-9]{40}',sha),path)
        require(need.setdefault(path,sha) == sha,'Conflicting blobs for '+path)
    for row in index:
        for name in filter(None,row['included_copies'].split('; ')):
            path = BUNDLE/name
            require(blob(path.read_bytes()) == row['git_blob'],'Wrong bytes: '+name)
            included.add(name)
    for dirname in ['native/kernel','witness/upstream']:
        expected = {p.relative_to(BUNDLE).as_posix() for p in (BUNDLE/dirname).iterdir() if p.is_file()}
        require(expected <= included,'Unlisted vendored files: '+str(expected-included))
    require(len(historical['source']) == revision['endpoints_checked'] == 8,'Missing historical endpoint pins')
    require(historical['ref'] == revision['historical_endpoint_commit'],'Wrong historical reference')
    for spec in historical['source']:
        require(need.get(spec['path']) == spec['git_blob'],'Historical endpoint changed: '+spec['path'])
    require(integrated['commit'] == revision['commit'],'Inconsistent endpoint build revision')
    for path,sha in integrated['git_blobs'].items():
        require(need.get(path) == sha,'Differing endpoint build pin: '+path)
    supplemental = json.loads((BUNDLE/'integration/packet_pins.json').read_text())
    require(supplemental['commit'] == revision['commit'],'Inconsistent supplemental build revision')
    for path,sha in supplemental['git_blobs'].items():
        require(need.get(path) == sha,'Differing supplemental build pin: '+path)
    graph = {r['module']:r for r in edges}
    reached = set()
    def visit(name):
        if name in reached:
            return
        reached.add(name)
        for child in graph[name]['in_project_imports'].split():
            visit(child)
    visit(revision['analytic_root'])
    require(reached == set(graph),'Unreachable or missing modules')
    require(len(graph) == len(edges) == revision['analytic_local_modules'],'Wrong module count')
    print(f"{len(included)} included copies match upstream Git blob identities.")
    print(f"All eight older endpoint blobs coincide with their current pins. {len(integrated['git_blobs'])} endpoint build pins agree.")
    print(f"{len(supplemental['git_blobs'])} supplemental root-project source pins agree.")
    print(f"{len(index)} main index paths, {len(declarations)} declaration anchors, {len(edges)} reachable source modules.")
    if args.checkout:
        rev=revision['commit']
        git=['git','-C',str(args.checkout)]
        paths=subprocess.check_output([*git,'ls-tree','-r',rev,'--','Analysis/GeneralizedRiemannHypothesis','Logic/PrimitiveRecursiveArithmetic/Derivations/Lean','Logic/PrimitiveRecursiveArithmetic/ConciseIPRA/Lean','lakefile.toml','lake-manifest.json','lean-toolchain'],text=True)
        tree={row.split('\t',1)[1]:row.split('\t',1)[0].split()[-1] for row in paths.splitlines()}
        for path,sha in need.items():
            require(tree.get(path) == sha,'Checkout tree mismatch: '+path)
        analytic_ids={row['git_blob'] for row in edges}
        request_ids=sorted(analytic_ids | {row['git_blob'] for row in declarations})
        proc=subprocess.run([*git,'cat-file','--batch'],input=('\n'.join(request_ids)+'\n').encode(),stdout=subprocess.PIPE,check=True)
        payloads={}
        offset=0
        for sha in request_ids:
            end=proc.stdout.index(b'\n',offset)
            identity,kind,length=proc.stdout[offset:end].split()
            require(identity.decode()==sha and kind==b'blob','Missing object '+sha)
            offset=end+1
            data=proc.stdout[offset:offset+int(length)]
            require(blob(data)==sha,'Wrong object bytes for '+sha)
            payloads[sha]=data.decode()
            offset+=int(length)+1
        for row in edges:
            names=imports(payloads[row['git_blob']])
            require([v for v in names if v in graph] == row['in_project_imports'].split(),'In-project import mismatch: '+row['module'])
            require([v for v in names if v not in graph] == row['external_imports'].split(),'Outside import mismatch: '+row['module'])
        for row in declarations:
            line=payloads[row['git_blob']].splitlines()[int(row['line'])-1]
            require(row['declaration'] in line,'Declaration location changed: '+row['declaration'])
        print(f"Verified {len(need)} distinct source paths against commit {rev}, all recorded analytic edges and declaration lines.")
    print('PASS')

if __name__ == '__main__':
    main()
