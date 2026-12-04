#!/usr/bin/env python3
"""Reproduce source verification, review probes, or supplied correctness suites.

All code checks use the Python standard library. Supplied suites run in a
temporary copy to preserve upstream files. New run logs are written under
rerun_results/. Saved review evidence under analysis/ is left intact by this
wrapper, including when audit scripts internally write their expected paths.
"""
from __future__ import annotations
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent

def verify_sources():
    manifest = json.loads((ROOT / 'source_manifest.json').read_text())
    for record in manifest['text_files']:
        path = ROOT / 'sources' / record['package'] / record['path']
        data = path.read_bytes()
        git_digest = hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()
        assert git_digest == record['blob_sha'], str(path)
        assert hashlib.sha256(data).hexdigest() == record['sha256'], str(path)
    print(f"Verified {len(manifest['text_files'])} exact source files.")

SUITES = [
    ('APFT', 'acted_persistent_finger_tree/src', ['test_apft.py']),
    ('SpineFingerTree', 'spine_finger_tree', ['-c', 'from test_spine_finger_tree import test_persistent_fuzz; test_persistent_fuzz()']),
    ('FusionSpineDeque', 'fusion_spine_deque', ['test_fusion_spine_deque.py']),
    ('AFSD', 'acted_fusion_spine_deque', ['test_acted_fusion_spine_deque.py']),
    ('LLFD', 'loglog_fusion_deque', ['test_loglog_fusion_deque.py']),
    ('DSD', 'direct_sparse_deque', ['test_direct_sparse_deque.py']),
    ('CDFR', 'content_defined_fingerprint_rope', ['src/test_cdfr.py']),
    ('FrameDeque', 'FrameDeque_research', ['-m', 'unittest', 'discover', '-s', 'tests', '-v']),
    ('FrameDeque_algebra', 'FrameDeque_research', ['tests/check_algebra.py']),
    ('FrameDeque_frames', 'FrameDeque_research', ['tests/check_frames.py']),
    ('CascadeSeq', 'CascadeSeq_research', ['-m', 'unittest', 'discover', '-s', 'code', '-p', 'test_*.py', '-v']),
    ('GaugeChain', 'GaugeChain_research_2026-12-03', ['tests/independent_validation.py']),
    ('Prism', 'prism_sequences_research_artifact', ['code/test_prism.py']),
    ('ResidualRope', 'ResidualRope_research_2026-12-03', ['code/test_residual_rope.py']),
    ('ResidualRope_certificate', 'ResidualRope_research_2026-12-03', ['code/certify_family.py']),
    ('ResidualRope_modes', 'ResidualRope_research_2026-12-03', ['code/demo_modes.py']),
    ('Saturation_profile', 'Saturation_Cost_Tree', ['code/test_profile_tree.py']),
    ('Saturation_events', 'Saturation_Cost_Tree', ['code/verify.py']),
    ('SeamDeque', 'SeamDeque_research_2026-12-03', ['code/verify.py']),
    ('SeamDeque_backbone', 'SeamDeque_research_2026-12-03', ['code/verify_backbone.py']),
]

def run_checks(supplied=False, audits=False):
    result_dir = ROOT / 'rerun_results'
    result_dir.mkdir(exist_ok=True)
    records = []
    with tempfile.TemporaryDirectory(prefix='catenable-review-') as tmp:
        work = Path(tmp)
        shutil.copytree(ROOT / 'sources', work / 'sources')
        (work / 'analysis' / 'tests').mkdir(parents=True)
        shutil.copytree(ROOT / 'analysis' / 'audit_code', work / 'analysis' / 'audit_code')
        jobs = []
        if supplied:
            jobs.extend((name, work / 'sources' / relative, args) for name, relative, args in SUITES)
        if audits:
            for name in ('structural_audit', 'apft_cold_queries', 'audit_cdfr'):
                jobs.append((name, work, [str(work / 'analysis' / 'audit_code' / (name + '.py'))]))
        for name, cwd, args in jobs:
            print(f'Running {name}...', flush=True)
            command = [sys.executable, *args]
            with (result_dir / (name + '.txt')).open('w', encoding='utf-8') as out:
                proc = subprocess.run(command, cwd=cwd, stdout=out, stderr=subprocess.STDOUT)
            records.append({'name': name, 'command': command, 'exit_code': proc.returncode})
        if audits:
            # The APFT probe emits its complete structured receipt on stdout.
            apft_log = result_dir / 'apft_cold_queries.txt'
            if apft_log.exists():
                parsed = json.loads(apft_log.read_text())
                (work / 'analysis' / 'tests' / 'apft_cold_queries.json').write_text(
                    json.dumps(parsed, indent=2) + '\n')
            for path in (work / 'analysis').rglob('*.json'):
                relative = path.relative_to(work / 'analysis')
                dest = result_dir / 'audit_json' / relative
                dest.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(path, dest)
        # Preserve newly generated supplied receipts without replacing old evidence.
        if supplied:
            for path in (work / 'sources').rglob('*.json'):
                relative = path.relative_to(work / 'sources')
                old = ROOT / 'sources' / relative
                if not old.exists() or path.read_bytes() != old.read_bytes():
                    dest = result_dir / 'supplied_json' / relative
                    dest.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copy2(path, dest)
    (result_dir / 'run_summary.json').write_text(json.dumps(records, indent=2) + '\n')
    failures = [r['name'] for r in records if r['exit_code']]
    if failures:
        raise SystemExit('Failed runs: ' + ', '.join(failures))
    print(f'Completed {len(records)} invocations; see rerun_results/.')

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--verify-sources', action='store_true')
    parser.add_argument('--supplied', action='store_true')
    parser.add_argument('--audits', action='store_true')
    args = parser.parse_args()
    if not any(vars(args).values()):
        parser.print_help()
        return
    if args.verify_sources:
        verify_sources()
    if args.supplied or args.audits:
        run_checks(supplied=args.supplied, audits=args.audits)

if __name__ == '__main__':
    main()
