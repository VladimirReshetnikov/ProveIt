#!/usr/bin/env python3
"""Reproduce pinned source hashes and textual symbol occurrences.

This is a source inventory, not a Lean dependency-graph or axiom checker.
Usage: python3 checks/audit_sources.py --repo /absolute/path/to/ProveIt
"""
import argparse
import hashlib
import json
import re
import subprocess
from pathlib import Path

PIN = '90cbcfd64f275b6e53d7bbf773391cbf0b127809'
BASE = Path('Analysis/GeneralizedRiemannHypothesis')
LEAN = BASE / 'Lean/grh'
SYMBOLS = [
    'mul_add_pow_mem_of_mul_pow_mem',
    'add_add_padicValNat_factorial_le',
    'mul_E_pow_mem_liftIdeal_one',
    'liftIdeal_le_of_p_pow_mem',
    'killsCokernel_of_p_pow_mem_liftIdeal',
    'mem_liftIdeal_zero_of_mem_liftIdeal_one_letterFrob',
    'mem_liftIdeal_of_mul_E_pow',
    'p_pow_mul_z_pow_mem_liftIdeal_of_le',
    'p_pow_mul_z_pow_div_mem_liftIdeal',
    'exists_forall_z_pow_mem_liftIdeal',
    'exists_z_pow_mem_liftIdeal',
    'killsCokernel_of_isUnramified',
    'exists_p_pow_mul_z_pow_mem_liftIdeal_and_le',
    'killsCokernel_zero_of_jumps_le',
    'killsCokernel_zero_of_next_le',
    'killsCokernel_of_isKillingCut',
    'isScaledCupCoboundary_of_stops',
]
FILES = [
    'README.md', 'lean-toolchain', 'lake-manifest.json',
    'src/Main.lean', 'src/Statements.lean',
    'src/New/Reduction/MainInequality.lean',
    'src/New/Reduction/OneSidedBound.lean',
    'src/New/Congruences/Lifting/CupProductBound.lean',
    'src/New/Congruences/Lifting/ExponentLattices.lean',
    'src/New/Congruences/Lifting/CutExponentBounds.lean',
    'src/New/Congruences/Lifting/CupOrthogonalityBounds.lean',
    'src/New/Congruences/Lifting/FewLowJumps.lean',
    'src/New/Congruences/Lifting/SafeMoves.lean',
    'src/New/Congruences/LocalLoss/CrystallineCocycles.lean',
]


def git(repo, *args):
    return subprocess.check_output(['git', '-C', str(repo), *args])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repo', required=True, type=Path)
    parser.add_argument('--output', type=Path,
                        default=Path(__file__).resolve().parents[1] / 'evidence/source_manifest.json')
    args = parser.parse_args()
    repo = args.repo.resolve()
    head = git(repo, 'rev-parse', 'HEAD').decode().strip()
    if head != PIN:
        raise SystemExit(f'Expected HEAD {PIN}; found {head}. No checkout was changed.')
    changed = git(repo, 'diff', '--name-only', PIN, '--', str(BASE)).decode().splitlines()
    if changed:
        raise SystemExit('Pinned tree has tracked working-copy edits: ' + ', '.join(changed))

    chosen = [LEAN / f for f in FILES]
    chosen.extend(sorted((repo / BASE / 'docs/guide').glob('*.tex')))
    source_files = []
    for selected in chosen:
        path = selected if selected.is_absolute() else repo / selected
        rel = path.relative_to(repo).as_posix()
        data = path.read_bytes()
        source_files.append({
            'path': rel, 'bytes': len(data),
            'physical_lines': len(data.splitlines()),
            'sha256': hashlib.sha256(data).hexdigest(),
            'git_blob': git(repo, 'rev-parse', f'{PIN}:{rel}').decode().strip(),
            'url': f'https://github.com/VladimirReshetnikov/ProveIt/blob/{PIN}/{rel}',
        })

    hits = {symbol: [] for symbol in SYMBOLS}
    pattern = re.compile(r'\b(' + '|'.join(map(re.escape, SYMBOLS)) + r')\b')
    totals = {}
    for directory in ['Lib', 'New']:
        paths = sorted((repo / LEAN / 'src' / directory).rglob('*.lean'))
        totals[directory] = {'files': len(paths), 'physical_lines': 0}
        for path in paths:
            lines = path.read_text().splitlines()
            totals[directory]['physical_lines'] += len(lines)
            for line_no, line in enumerate(lines, 1):
                for symbol in set(pattern.findall(line)):
                    hits[symbol].append({'path': path.relative_to(repo).as_posix(),
                                         'line': line_no, 'text': line.strip()})

    proposal_root = repo / BASE / 'docs/proposals'
    proposal_files = []
    for path in sorted(proposal_root.rglob('*')):
        if path.is_file() and path.suffix in {'.tex', '.md', '.txt'}:
            data = path.read_bytes()
            proposal_files.append({'path': path.relative_to(repo).as_posix(),
                                    'sha256': hashlib.sha256(data).hexdigest(),
                                    'bytes': len(data)})
    result = {
        'repository': 'VladimirReshetnikov/ProveIt', 'commit': PIN,
        'scope': 'Pinned bytes and textual occurrences only; comments included in occurrence map. Not an elaborated Lean dependency closure.',
        'source_files': source_files, 'source_totals': totals,
        'symbol_occurrences': hits,
        'proposal_directory_count': len([p for p in proposal_root.iterdir() if p.is_dir()]),
        'proposal_prose_file_inventory': proposal_files,
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps({'commit': PIN, 'source_files': len(source_files),
                      'proposal_prose_files': len(proposal_files),
                      'output': str(args.output)}, indent=2))


if __name__ == '__main__':
    main()
