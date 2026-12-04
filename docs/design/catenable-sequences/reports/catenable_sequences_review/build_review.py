#!/usr/bin/env python3
"""Build this report with pdfLaTeX/BibTeX or Tectonic."""
from pathlib import Path
import argparse
import shutil
import subprocess

ROOT = Path(__file__).resolve().parent

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--engine', choices=['auto', 'pdflatex', 'tectonic'], default='auto')
    parser.add_argument('--cached', action='store_true', help='Tectonic: use cached resources only')
    args = parser.parse_args()
    engine = args.engine
    if engine == 'auto':
        format_available = False
        if all(shutil.which(t) for t in ('pdflatex', 'bibtex', 'kpsewhich')):
            result = subprocess.run(['kpsewhich', 'pdflatex.fmt'], capture_output=True)
            format_available = result.returncode == 0 and bool(result.stdout.strip())
        engine = 'pdflatex' if format_available else 'tectonic'
    if engine == 'pdflatex':
        for tool in ('pdflatex', 'bibtex'):
            if not shutil.which(tool):
                raise SystemExit(f'Required command not found: {tool}')
        commands = [
            ['pdflatex', '-interaction=nonstopmode', '-halt-on-error', 'review.tex'],
            ['bibtex', 'review'],
            ['pdflatex', '-interaction=nonstopmode', '-halt-on-error', 'review.tex'],
            ['pdflatex', '-interaction=nonstopmode', '-halt-on-error', 'review.tex'],
        ]
    else:
        if not shutil.which('tectonic'):
            raise SystemExit('Install a working pdfLaTeX/BibTeX distribution or Tectonic.')
        command = ['tectonic', '--keep-logs', '--keep-intermediates', '--untrusted']
        if args.cached:
            command.append('--only-cached')
        commands = [command + ['review.tex']]
    log = ROOT / 'build_transcript.txt'
    with log.open('w', encoding='utf-8') as out:
        for command in commands:
            out.write('$ ' + ' '.join(command) + '\n')
            out.flush()
            result = subprocess.run(command, cwd=ROOT, stdout=out,
                                    stderr=subprocess.STDOUT, check=False)
            if result.returncode:
                raise SystemExit(f'Build failed: see {log}')
    assert (ROOT / 'review.pdf').stat().st_size > 10000
    print(f'Built review.pdf with {engine}')

if __name__ == '__main__':
    main()
