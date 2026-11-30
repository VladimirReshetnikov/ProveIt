"""Regenerate the three independent scalar proofs and exercise negative controls."""
import copy
import hashlib
import json
from pathlib import Path
import subprocess
import sys
from build_packet import cancel, cancel_reverse, square_slack

HERE = Path(__file__).resolve().parent
CHECKER = HERE / 'raw_checker.py'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def run(packet, should_accept):
    result = subprocess.run([sys.executable, str(CHECKER)], input=json.dumps(packet),
                            capture_output=True, text=True)
    expected = (0, 'ACCEPT\n') if should_accept else (1, '')
    require((result.returncode, result.stdout) == expected, 'unexpected checker response')


def replay(name, generate):
    data = (HERE / (name + '.json')).read_bytes()
    packet = json.loads(data)
    require(packet == generate(), 'regeneration differs for ' + name)
    run(packet, True)
    for i in range(len(packet['context'])):
        damaged = copy.deepcopy(packet)
        damaged['context'].pop(i)
        run(damaged, False)
    wrong = copy.deepcopy(packet)
    wrong['goal'][2] = ['s', wrong['goal'][2]]
    run(wrong, False)
    print(name, hashlib.sha256(data).hexdigest(), 'ACCEPT; three negative controls REJECT')


if __name__ == '__main__':
    require(hashlib.sha256(CHECKER.read_bytes()).hexdigest()
            == '6af3134ce7c917d54b77ce552038ac23bac359b2b77ef78b181ddde291848556',
            'raw checker changed')
    for name, generate in [('dyadic_upper',cancel),('dyadic_lower',cancel_reverse),
                           ('square_budget',square_slack)]:
        replay(name, generate)
