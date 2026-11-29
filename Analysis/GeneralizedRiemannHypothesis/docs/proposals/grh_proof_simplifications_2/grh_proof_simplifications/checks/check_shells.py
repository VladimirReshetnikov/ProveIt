"""Exact shell-budget regression and optional source accounting on the pinned checkout."""
from fractions import Fraction as Q
from hashlib import sha1
from itertools import product
from pathlib import Path
import argparse
import random


def arithmetic_checks():
    rng = random.Random(42761)
    tests = 0
    for n in list(range(1,49)) + [251,1024,10**6]:
        a, d, s = 400*n**2, 50_000*n**2, 9*n
        u = 1_500_000*n**3 + 25_000*n**2 + 1
        reserve = a*(d+s)
        scale = u + 3*reserve + 1
        assert reserve <= 20_003_600*n**4 < 90_000_000*n**4
        assert scale <= 61_535_802*n**4 < 400_000_000*n**4
        for logL, energy in product([Q(1), Q(3,2), Q(23,7)], [0, Q(1,12), Q(7,3)]):
            threshold = 3*a*logL
            crossover = threshold + a*energy
            heights = [0, threshold-1, threshold, threshold+Q(1,3), crossover, crossover+Q(1,5), 9*crossover]
            heights += [Q(rng.randrange(0, 100*a),rng.randrange(1,8)) for _ in range(4)]
            for height, r, surplus in product(heights, (0,1,37), (0,13)):
                # height=log2(H), energy=-log2(E), decay=-log2(min(E,sigma)).
                decay = max(energy, Q(height)/a - 3*logL)
                v = reserve+r+surplus
                one_frame = u*logL + d*height - v*decay
                target = (u+3*reserve)*logL -r*energy-s*height
                assert one_frame <= target
                tests += 1
    print(f"{tests:,} exact logarithmic piece bounds; n from 1 to 10^6, with both switches tested.")


def model_ideal_checks():
    tests = 0
    for residue_sizes, m, n in [((5,5),1,1),((2,3,5),2,1),((2,2),2,2),((3,9,27),1,1)]:
        zeta = Q(1)
        for q in residue_sizes:
            zeta *= 1 / (1-Q(1,q**m))
        assert zeta <= 2 and m < 9*n
        for cutoff in (1,2,5,8):
            indices = []
            for valuations in product(range(cutoff+1),repeat=len(residue_sizes)):
                norm = 1
                for q, b in zip(residue_sizes,valuations):
                    norm *= q**b
                indices.append(norm)
            actual = sum(Q(1,h**(9*n)) for h in indices)
            assert actual <= sum(Q(1,h**m) for h in indices) <= zeta
            expected = Q(1)
            for q in residue_sizes:
                expected *= sum(Q(1,q**(j*9*n)) for j in range(cutoff+1))
            assert actual == expected
            tests += len(indices)
    print(f"{tests:,} finite-index ideal tuples in 16 truncated DVR-product examples; exact Euler products verified.")


def code_lines(lines):
    depth=0
    for line in lines:
        code=[]; i=0
        while i<len(line):
            if line[i:i+2]=='/-':
                depth+=1; i+=2
            elif depth and line[i:i+2]=='-/':
                depth-=1; i+=2
            elif depth:
                i+=1
            elif line[i:i+2]=='--':
                break
            else:
                code.append(line[i]); i+=1
        yield bool(''.join(code).strip())


def source_checks(repo):
    base=repo/'Analysis/GeneralizedRiemannHypothesis/Lean/grh/src'
    files={'Shells': [(47,279)], 'FiniteShells':[(184,262)], 'RealShells':[]}
    names=['OneFrame','Gains','StandardLevel']+list(files)
    for name in names:
        data=(base/'New/Spanning/Frames'/(name+'.lean')).read_bytes()
        blob=sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
        print(name,blob)
        lines=data.decode().splitlines(); code=list(code_lines(lines))
        for lo,hi in files.get(name,[]):
            print(f"  {lo}-{hi}: {hi-lo+1} physical lines and {sum(code[lo-1:hi])} nonblank, noncomment lines")
    anchors={
        'OneFrame':('theorem Gauge.headDensity_mul_lintegral_le_mul_pairingNormSq',),
        'Gains':('theorem Gauge.formMajorant_sq_le_of_floorMassLe', 'theorem Gauge.formMajorant_sq_le '),
        'StandardLevel':('theorem idealZeta_le_two',),
        'FiniteShells':('theorem exists_gauge_idealShell_subset','theorem hasDeepVector_of_mem_idealShell','theorem lintegral_shells_le'),
        'RealShells':('lemma isShell_dyadicShell','lemma formConst_mul_lintegral_le')}
    for name, labels in anchors.items():
        lines=(base/'New/Spanning/Frames'/(name+'.lean')).read_text().splitlines()
        for label in labels:
            matches=[i for i,v in enumerate(lines,1) if label in v]; assert len(matches)==1
            print(f"  {name}:{matches[0]} {label.strip()}")
    for needle in ('IsShell','lintegral_le_of_shells','two_pow_clog_le_two_mul'):
        hits=[]
        for item in base.rglob('*.lean'):
            content=item.read_text()
            if needle not in content:
                continue
            lines=content.splitlines()
            if any(c and needle in line for line,c in zip(lines,code_lines(lines))):
                hits.append(item.stem)
        print('  code clients of '+needle+': '+', '.join(sorted(hits)))


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('repo',nargs='?',type=Path,help='path to pinned ProveIt checkout')
    args=parser.parse_args()
    arithmetic_checks(); model_ideal_checks()
    if args.repo:
        source_checks(args.repo)
