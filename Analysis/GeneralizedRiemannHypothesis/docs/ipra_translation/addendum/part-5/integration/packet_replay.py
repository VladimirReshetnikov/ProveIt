"""Compile the packet proof portfolio against the original ProveIt calculus.

Usage: python3 integration/packet_replay.py /path/to/ProveIt [--lake /path/to/lake]
All generated compatibility modules and object files live in a fresh directory.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
NATIVE = HERE.parent / 'native'
PINS = json.loads((HERE / 'pins.json').read_text())
ADDITIONS = runpy.run_path(str(NATIVE / 'replay.py'))['ADDITIONS']
EXTENSIONS = {'GeometricFilter': 'filter', 'BoundedTransfers': 'witness', 'PrimeField': 'field'}
for ext, directory in EXTENSIONS.items():
    ADDITIONS[ext] = runpy.run_path(str(HERE.parent / directory / 'replay.py'))['EXPECTED']
PROJECT = {
    'ProjectBezout': {'stockSigns', 'gcdAtPrime', 'offOneAtPrime'},
    'StockFermat': {'canonicalInverseAtPrime', 'powersAgree', 'remaindersAgree', 'primeAccepted', 'packetFrobenius'},
    'ProjectReduction': {'packetGcdAtPrime', 'packetCoprimeAtPrime'},
}
ADDITIONS.update(PROJECT)
PACKET_PINS = json.loads((HERE / 'packet_pins.json').read_text())
TRUST = {'propext', 'Classical.choice', 'Quot.sound'}


def check_pin(path, expected):
    data = path.read_bytes()
    digest = hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()
    if digest != expected:
        raise ValueError('Unexpected bytes in ' + str(path))


def command(cwd, args, env=None):
    process = subprocess.run(args, cwd=cwd, env=env, text=True,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if process.returncode:
        raise SystemExit(process.stdout)
    return process.stdout.strip()


def once(text, old, new):
    if text.count(old) != 1:
        raise ValueError('Expected a unique occurrence of ' + old)
    return text.replace(old, new)


def in_project(name, source):
    if name == 'ArithmeticBase':
        # The evaluator uses supplementary PR primitives. Keep those primitives and
        # their proofs, plus the private simplification lemmas those proofs use.
        helpers = source[source.index('private theorem ev_le '):source.index('/-- Exclusive scan')]
        return ('import ClosedAdapter\nimport IPRADerivations.AnalyticNumberTheory.Riemann.ArithmeticReading\n'
                'namespace LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PacketLanguage\n'
                'variable {ctx : List String}\n' + helpers + source[source.index('def pickR :='):])
    if name == 'ClosedAdapter':
        # RealReceiver is compiled verbatim from the pinned repository adapter.
        return ('import RealReceiver\n'
                'abbrev vecEntry {α : Type u} {n : Nat} (a : α) (s : Fin n → α) '
                ': Fin (n+1) → α := Fin.cases a s\n')
    if name == 'ObjectEndpoint':
        # The preceding namespace redeclares lemmas already imported by RealReceiver.
        return 'import ClosedAdapter\n' + source[source.index('namespace GRHPort'):]
    if name == 'OptionalRoot':
        # Import the original square-root implementation and lemmas. Keep the
        # two supplementary substitution names and the original GRHPort suffix.
        aliases = source[source.index('@[simp] theorem rootSubstLe'):source.index('/-- The numeral')]
        return ('import PacketEndpoint\nimport IPRADerivations.Core.Pairing\n'
                'namespace LeanProofs.IPRA\nopen LeanProofs.ConciseIPRA\n'
                'variable {n : Nat}\n' + aliases + '\nend LeanProofs.IPRA\n' +
                source[source.index('namespace GRHPort.Compiler'):])
    if name == 'Descent':
        return once(source, '  apply le_antisymm\n', '  apply LeanProofs.IPRA.le_antisymm\n')
    if name in ('RootIndicator', 'ExponentDescent', 'PacketIntersection', 'GeometricFilter'):
        return once(source, 'GRHPort.Division.R,Q,', 'GRHPort.Division.R,GRHPort.Division.Q,')
    return source


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('root', type=Path)
    parser.add_argument('--lake', default='lake')
    args = parser.parse_args()
    root = args.root.resolve()
    if command(root, ['git', 'rev-parse', 'HEAD']) != PINS['commit'] or PACKET_PINS['commit'] != PINS['commit']:
        raise SystemExit('Unexpected ProveIt revision.')
    for name, digest in {**PINS['git_blobs'], **PACKET_PINS['git_blobs']}.items():
        check_pin(root / name, digest)
    manifest = json.loads((NATIVE / 'sources.json').read_text())
    if manifest['commit'] != PINS['commit']:
        raise ValueError('Different supplemental source revision.')
    modules = {}
    for spec in manifest['files']:
        path = NATIVE / 'kernel' / spec['filename']
        check_pin(path, spec['git_blob'])
        if path.suffix == '.lean':
            modules[path.stem] = path
    disk = HERE.parent / 'witness'
    disk_sources = json.loads((disk / 'sources.json').read_text())
    if disk_sources['commit'] != PINS['commit']:
        raise ValueError('Different disk source revision.')
    for spec in disk_sources['files']:
        path = disk / 'upstream' / spec['filename']
        check_pin(path, spec['git_blob'])
        if path.suffix == '.lean':
            modules[path.stem] = path
    for name in ADDITIONS:
        folder = HERE.parent / EXTENSIONS[name] if name in EXTENSIONS else NATIVE
        modules[name] = (HERE if name in PROJECT else folder) / (name + '.lean')
    print('ProveIt', PINS['commit'], flush=True)
    lake = args.lake
    command(root, [lake, 'build', *(t + ':olean' for t in [*PINS['targets'], *PACKET_PINS['targets']])])
    for package, rev in PINS['packages'].items():
        if command(root / '.lake/packages' / package, ['git', 'rev-parse', 'HEAD']) != rev:
            raise SystemExit('Different dependency revision: ' + package)
    lean = Path(command(root, [lake, 'env', 'lean', '--print-prefix'])) / 'bin' / 'lean'
    version = command(root, [str(lean), '--version'])
    if 'version 4.32.0,' not in version:
        raise ValueError(version)
    print(version, flush=True)
    rootpath = command(root, [lake, 'env', 'printenv', 'LEAN_PATH'])
    count = 0
    with tempfile.TemporaryDirectory(prefix='grh-authentic-packet-') as temp:
        build = Path(temp)
        env = dict(os.environ, LEAN_PATH=str(build) + os.pathsep + rootpath)
        made = set()

        def compile_one(name, text):
            src = build / (name + '.lean')
            src.write_text(text)
            out = command(build, [str(lean), '-o', name + '.olean', src.name], env)
            if not (build / (name + '.olean')).is_file():
                raise ValueError('Missing object file: ' + name)
            if 'sorryAx' in out or 'declaration uses ' + "'sorry'" in out:
                raise ValueError(out)
            return out

        compile_one('RealReceiver', (root / PINS['adapter']).read_text())
        print('Built the unmodified receiver', flush=True)

        def compile_module(name):
            nonlocal count
            if name in made:
                return
            src = in_project(name, modules[name].read_text())
            for dep in re.findall(r'^import (\w+)', src, flags=re.M):
                if dep in modules:
                    compile_module(dep)
            result = compile_one(name, src)
            print('Built', name, flush=True)
            if name in ADDITIONS:
                found = re.findall(r"'(GRHPort\.\w+\.(\w+))' depends on axioms: \[([^]]*)\]", result)
                if {short for _, short, _ in found} != set(ADDITIONS[name]):
                    raise ValueError('Missing theorems in ' + result)
                for full, _, audits in found:
                    deps = {a.strip() for a in audits.split(',')}
                    if not deps <= TRUST:
                        raise ValueError('Unexpected host audit: ' + full + ': ' + str(deps))
                    print('  ' + full + ' [' + ', '.join(sorted(deps)) + ']', flush=True)
                    count += 1
            made.add(name)

        for name in ADDITIONS:
            compile_module(name)
        if set(modules) != made:
            raise ValueError('Unvisited modules: ' + str(set(modules) - made))
    print(f'{len(modules)} supplemental modules; {count} new theorem audits. PASS')


if __name__ == '__main__':
    main()
