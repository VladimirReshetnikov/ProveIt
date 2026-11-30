"""Regenerate, replay and apply two negative controls to the native certificate."""
import copy
import hashlib
import json
from pathlib import Path
import subprocess
import sys

from build_blocks import certificate

HERE = Path(__file__).resolve().parent


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check(label, packet, accept):
    proc = subprocess.run([sys.executable, str(HERE / 'raw_checker.py')],
                          input=json.dumps(packet), capture_output=True, text=True)
    required = (0, 'ACCEPT\n') if accept else (1, '')
    if (proc.returncode, proc.stdout) != required:
        raise RuntimeError(f'{label}: unexpected result {proc.returncode}, {proc.stdout!r}')
    print(f'{label}: {"ACCEPT" if accept else "REJECT"}')


def remove_inner_inductions(node):
    if not isinstance(node, list):
        return node
    if node and node[0] == 'de':
        return None
    return [remove_inner_inductions(child) for child in node]


def main():
    assert digest(HERE / 'raw_checker.py') == '6af3134ce7c917d54b77ce552038ac23bac359b2b77ef78b181ddde291848556'
    assert digest(HERE / 'affine_blocks.json') == '0752812fe6240397da1150e5d9fea84c5510d29428f60458bebbab66bde394a7'
    packet = json.loads((HERE / 'affine_blocks.json').read_text())
    assert packet == certificate()
    check('nested affine block proof', packet, True)
    wrong = copy.deepcopy(packet)
    block = wrong['goal'][2][3]
    assert block[0] == 'i'
    block[1] = ['s', block[1]]
    check('one extra update in each block', wrong, False)
    missing = copy.deepcopy(packet)
    proof = missing['proof']
    proof[2] = remove_inner_inductions(proof[2])
    assert missing != packet
    check('inner induction erased', missing, False)


if __name__ == '__main__':
    main()
