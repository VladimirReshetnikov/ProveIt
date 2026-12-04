#!/usr/bin/env python3
"""Reproduce the tests, operation counts, and optionally the paper PDF."""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import shutil
import subprocess
import sys
import time


ROOT = Path(__file__).resolve().parent


def run(command: list[str], cwd: Path, transcript: list[str]) -> None:
    completed = subprocess.run(command, cwd=cwd, text=True,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    transcript.append('$ ' + ' '.join(command) + '\n' + completed.stdout)
    if completed.returncode:
        print(completed.stdout)
        raise RuntimeError(f'Command failed with status {completed.returncode}: {command}')


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--pdf', action='store_true', help='also compile the LaTeX paper')
    args = parser.parse_args()
    results = ROOT / 'results'
    results.mkdir(exist_ok=True)
    transcript: list[str] = []
    started = time.perf_counter()
    run([sys.executable, '-m', 'unittest', '-v', 'test_path_index', 'test_general_tree'],
        ROOT / 'code', transcript)
    run([sys.executable, 'experiment_path.py'], ROOT / 'code', transcript)
    run([sys.executable, 'run_general_experiments.py'], ROOT / 'code', transcript)
    (results / 'reproduction_log.txt').write_text('\n'.join(transcript))
    receipt = {
        'status': 'passed',
        'python': sys.version.split()[0],
        'test_modules': ['test_path_index', 'test_general_tree'],
        'experiments': ['fixed_eight_edit_path_replay', 'general_tree_reduction'],
        'elapsed_seconds_including_tests_and_experiments': round(time.perf_counter() - started, 3),
        'timing_is_not_a_benchmark': True,
        'general_tree_top_tree_implemented': False,
        'path_specialization_asymptotic_implementation': True,
    }
    (results / 'reproduction_receipt.json').write_text(json.dumps(receipt, indent=2) + '\n')
    if args.pdf:
        paper_log: list[str] = []
        if shutil.which('tectonic'):
            command = ['tectonic', '--keep-logs', 'paper.tex']
        else:
            command = ['latexmk', '-pdf', '-interaction=nonstopmode', '-halt-on-error', 'paper.tex']
        run(command, ROOT / 'paper', paper_log)
        (results / 'latex_build.txt').write_text('\n'.join(paper_log))
    print('All tests and experiments passed. Results are in results/.')
    if args.pdf:
        print('Compiled paper/paper.pdf.')


if __name__ == '__main__':
    main()
