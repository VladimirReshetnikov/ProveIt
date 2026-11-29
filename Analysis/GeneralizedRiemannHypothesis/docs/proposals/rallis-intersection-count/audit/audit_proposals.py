"""List all proposal TeX sources, record their exact bytes and find specific Rallis markers.

Usage: python audit_proposals.py PATH_TO_PROVEIT
"""
import hashlib
import json
import re
import sys
from pathlib import Path

root = Path(sys.argv[1]) / 'Analysis/GeneralizedRiemannHypothesis/docs/proposals'
markers = re.compile(r'Rallis|SiegelWeil/NeighbourLattices|stepWeight|summable_norm_vacuumCoeff|tsum_ofReal_norm_vacuumCoeff_le', re.I)
reports = []
for path in sorted(root.rglob('*.tex')):
    data = path.read_bytes()
    hits = [i for i, line in enumerate(data.decode().splitlines(), 1) if markers.search(line)]
    reports.append({'path': str(path.relative_to(root)), 'sha256': hashlib.sha256(data).hexdigest(), 'marker_lines': hits})
print(json.dumps({'scope': 'All TeX files in the linked proposals tree. Semantic comparison is in proposal-comparison.tsv.', 'folders': sorted(p.name for p in root.iterdir() if p.is_dir()), 'reports': reports}, indent=2))
