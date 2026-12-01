#!/usr/bin/env python3
"""Verify input blobs, rebuild in isolation, and check the new theorem audits."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
UP = HERE / 'upstream'
BASE = ('ClosedAdapter', 'ObjectEndpoint', 'PacketEndpoint', 'OptionalRoot',
        'FactorScan', 'UnitMask', 'FirstLayer', 'LinearDivisors', 'QuotientEdge', 'ResidueWord', 'LogFloor', 'RawEndpoint', 'CountBudget')
AUDITS = {
    'Division': {'divideWitness', 'divideZero', 'digitWitness', 'euclidean', 'quotientBounds', 'witness'},
    'Horner': {'coefficientAbove', 'coefficientBelow', 'coefficientConstant', 'coefficientLeading',
               'convolutionConstant', 'convolutionSuccessor'},
    'LinearTest': {'productHorner'},
    'RadixWitness': {'concatenate', 'repunitFits', 'repunitCoefficient', 'cycloInterior'},
    'RootOfUnity': {'geometricProduct'},
    'FactorWitness': {'someWitness', 'dividesCyclo', 'positiveCycloFirst', 'positiveCycloAll'},
    'VariableWord': {'complementCancels', 'shiftDigit', 'wordFits', 'decode'},
    'LinearWitness': {'candidateProduct', 'divisorOfRoot'},
    'BoolElim': {'allAcceptedRow', 'anyAcceptedRow', 'allIsBit'},
    'Backward': {'uniqueComplement', 'forcedDigit'},
    'Descent': {'rootFromProduct'},
    'FactorEquivalence': {'productForcesRoot', 'rootOfDivisor', 'linearDivisorEquivalence'},
    'PowerCriterion': {'dPower', 'divisorPowerEquivalence'},
    'RootIndicator': {'indicatorRow', 'cycloFirstRootSum'},
}
def main():
    pins = json.loads((UP / 'pins.json').read_text())
    for name, expected in pins['blobs'].items():
        data = (UP / name).read_bytes()
        git_header = b'blob ' + str(len(data)).encode() + b'\0'
        if hashlib.sha1(git_header + data).hexdigest() != expected:
            raise ValueError(f'Upstream blob mismatch for {name}')
    adapter = (UP / 'ClosedAdapter.lean').read_text()
    for name in ('PacketLanguage', 'PolynomialCode'):
        original = (UP / 'sources' / (name + '.lean')).read_text()
        if original[original.index('namespace LeanProofs'):] not in adapter:
            raise ValueError(f'Pinned namespace mismatch for {name}')
    lean = shutil.which(os.environ.get('LEAN', 'lean'))
    if not lean:
        raise SystemExit('Set LEAN to the full path of Lean 4.32.0.')
    print(subprocess.check_output([lean, '--version'], text=True).strip(), flush=True)
    print(f'Upstream {pins["commit"]}, {len(pins["blobs"])} Git blob identities verified.', flush=True)
    with tempfile.TemporaryDirectory(prefix='ipra-division-') as tmp:
        env = dict(os.environ, LEAN_PATH=tmp)
        for module in (*BASE, *AUDITS):
            source = (HERE if module in AUDITS else UP) / (module + '.lean')
            shutil.copyfile(source, Path(tmp) / source.name)
            result = subprocess.run([lean, '-o', module + '.olean', source.name], cwd=tmp, env=env,
                                    text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if result.returncode:
                raise SystemExit(result.stdout)
            print(f'Built {module}', flush=True)
            if module in ('LogFloor', 'RawEndpoint'):
                print(result.stdout, end='', flush=True)
            if module in AUDITS:
                found = re.findall(r"'GRHPort\.\w+\.(\w+)' depends on axioms: \[([^]]*)\]", result.stdout)
                if set(dict(found)) != AUDITS[module] or any(set(ax.split(', ')) != {'propext','Quot.sound'} for _,ax in found):
                    raise ValueError('Unexpected audit results: ' + result.stdout)
                print(result.stdout, end='', flush=True)
    print('PASS')
if __name__ == '__main__':
    main()
