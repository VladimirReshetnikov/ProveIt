"""Run the bounded examples; optionally rebuild every included Lean proof."""
import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--lean', action='store_true')
    parser.add_argument('--numeric', action='store_true', help='independent high-precision d=23 comparison, requires mpmath')
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    if not __debug__:
        raise RuntimeError("Run Python with assertions enabled.")
    for name, expected in [('disk_certificate.py', 'b4de98c7184bf589959f8e74186f90ba8b933333'),
                           ('attachment_evaluator.py', 'a2c8794c1ca62f0b23da3ac448df7df0b5a697b5')]:
        data = (root/'checks'/'upstream'/name).read_bytes()
        if hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest() != expected:
            raise ValueError(f'Upstream disk source changed: {name}')
    for script in ('checks/disk_bounds.py', 'checks/positive_step.py', 'checks/cm_unit_jets.py', 'checks/cm_9239.py',
                   'quant_artifacts/signed_height.py', 'quant_artifacts/paired_frequency.py'):
        print(script, flush=True)
        extra = ['--numeric'] if args.numeric and script.endswith('cm_unit_jets.py') else []
        subprocess.run([sys.executable, '-B', str(root/script), *extra], cwd=root, check=True)
    if args.lean:
        lean = shutil.which(os.environ.get('LEAN', 'lean'))
        if not lean:
            raise RuntimeError('Set LEAN to Lean 4.32.0 or place lean on PATH.')
        subprocess.run([sys.executable, '-B', str(root/'formal_artifacts/replay.py')], cwd=root, check=True)
        result = subprocess.run([lean, str(root/'checks/CM9239.lean')], cwd=root, check=True, text=True, capture_output=True)
        print(result.stdout, end='')
        if result.stdout.count('does not depend on any axioms') < 2:
            raise ValueError('Unexpected CM finite-check axiom report.')
    print('All requested replays passed.')


if __name__ == '__main__':
    main()
