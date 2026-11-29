"""Compare the analytic patch with a ProveIt checkout and its exact-proof fixture."""
from collections import defaultdict
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

PARENT = Path(__file__).resolve().parents[1]
PATCH = PARENT / 'patches' / 'cm-addition-laws.patch'
FIXTURE = (PARENT / 'lean' / 'SourceInterfaces.lean').read_text()
CHECKOUT = Path(sys.argv[1]).resolve()
SRC = Path('Analysis/GeneralizedRiemannHypothesis/Lean/grh/src')
THETA = Path('Lib/CM/Sigma/ThetaSections.lean')
DOUBLE = Path('Lib/CM/Integrality/Doubling.lean')
GONE = ['exists_mul_sigma_sq_eq_translatedX_mul_theta_sq', 'translatedX_mul_translatedX_add_t',
        'twistedTranslate_t_sigma_zero_ne_zero', 'sigma_add_t', 'theta_add_t',
        'twistedTranslate_t_sigma_zero_pow_four']
TARGETS = {THETA: 'sigma_sq_eq_translatedX_mul_theta_sq', DOUBLE: 'sigma_two_mul_eq'}

def text_of_lemma(content, name):
    start = content.index('lemma ' + name + ' {')
    return content[start:content.index('\n\n', start)]

def get_locations(content):
    hits = defaultdict(list)
    for i, line in enumerate(content.splitlines(), 1):
        for name in GONE:
            if re.search(r'(?<!\w)' + name + r'(?!\w)', line):
                hits[name].append(i)
    return hits

print(subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=CHECKOUT, text=True).strip())
subprocess.run(['git','apply','--check',str(PATCH)],cwd=CHECKOUT,check=True)
print(subprocess.check_output(['git', 'apply', '--numstat', str(PATCH)], cwd=CHECKOUT,text=True).strip())
with tempfile.TemporaryDirectory() as staging:
    stage = Path(staging)
    for file in TARGETS:
        target = stage / SRC / file
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy(CHECKOUT / SRC / file, target)
    subprocess.run(['git','apply',str(PATCH)],cwd=stage,check=True)
    for file,name in TARGETS.items():
        patched = (stage / SRC / file).read_text()
        assert text_of_lemma(patched,name) == text_of_lemma(FIXTURE,name), name
        print(name, 'declaration and proof body match the checked fixture verbatim')
    for file in sorted((CHECKOUT / SRC).rglob('*.lean')):
        relative = file.relative_to(CHECKOUT / SRC)
        original = file.read_text()
        after = (stage / SRC / relative).read_text() if relative in TARGETS else original
        assert not get_locations(after), relative
        hits = get_locations(original)
        for name, lines in hits.items():
            print(name, f'{relative}:{",".join(map(str,lines))}')
    print('All textual occurrences in src/ of the six removed declarations are in retired code.')
