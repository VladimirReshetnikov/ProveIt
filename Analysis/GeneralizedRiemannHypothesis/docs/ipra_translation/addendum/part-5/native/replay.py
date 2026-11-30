#!/usr/bin/env python3
"""Verify upstream Git object identities, build all dependencies, and audit theorems."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
ADDITIONS = {
    'ExponentDescent': ['powerAdd', 'rootMultiple', 'euclideanExponent', 'bezoutRoots'],
    'PacketIntersection': ['prefixCongr', 'intersectionPrefix', 'intersectionPacket'],
    'PacketEdges': ['oneDegree', 'packetNonzeroBudget', 'binaryFirst'],
    'OneDegree': ['factorDegreeOne', 'allLayers'],
    'FrobeniusReduction': ['torsionPeriod', 'packetReduction', 'coprimePacket'],
    'TraceLift': ['unitCancel', 'traceToCount'],
    'RHProduct': ['primeProductDegreeOne', 'excessRH', 'rhEquivalence'],
    'RectangularSums': ['interchange'],
}

def main():
    manifest = json.loads((ROOT / 'sources.json').read_text())
    modules = {}
    for spec in manifest['files']:
        path = ROOT / 'kernel' / spec['filename']
        data = path.read_bytes()
        blob = b'blob ' + str(len(data)).encode() + b'\0' + data
        if hashlib.sha1(blob).hexdigest() != spec['git_blob']:
            raise RuntimeError(f'Upstream hash mismatch for {path.name}')
        if path.suffix == '.lean':
            modules[path.stem] = path
    print(f"{len(manifest['files'])} upstream files verified at {manifest['commit']}", flush=True)
    for name in ADDITIONS:
        modules[name] = ROOT / (name + '.lean')
    lean = shutil.which(os.environ.get('LEAN', 'lean'))
    if lean is None:
        raise SystemExit('Set LEAN to the path of the Lean 4.32.0 compiler.')
    version = subprocess.check_output([lean, '--version'], text=True).strip()
    if 'version 4.32.0,' not in version:
        raise RuntimeError('Expected Lean 4.32.0, received ' + version)
    print(version, flush=True)
    with tempfile.TemporaryDirectory(prefix='ipra-packet-') as td:
        work = Path(td)
        env = dict(os.environ, LEAN_PATH=td)
        built = set()
        def build(name):
            if name in built:
                return
            path = modules[name]
            for dep in re.findall(r'^import (\w+)', path.read_text(), flags=re.M):
                if dep in modules:
                    build(dep)
            shutil.copyfile(path, work / path.name)
            result = subprocess.run([lean, '-o', name+'.olean', path.name], cwd=work,
                env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if result.returncode:
                raise RuntimeError(result.stdout)
            print(f'Built {name}', flush=True)
            if name in ADDITIONS:
                audit = re.findall(r"'GRHPort\.\w+\.(\w+)' depends on axioms: \[([^\]]*)\]", result.stdout)
                if {n for n,_ in audit} != set(ADDITIONS[name]) or any(
                        set(ax.split(', ')) != {'propext', 'Quot.sound'} for _,ax in audit):
                    raise RuntimeError('Unexpected axiom audit: '+result.stdout)
                print(result.stdout, end='', flush=True)
            built.add(name)
        build('RHProduct')
        build('RectangularSums')
        if built != modules.keys():
            raise RuntimeError('Unused or missing source modules')
        print('PASS', flush=True)

if __name__ == '__main__':
    main()
