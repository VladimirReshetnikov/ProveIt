"""Verify the original archive and reconstruction ranges used in the endpoint chapter."""
import argparse
import csv
from hashlib import sha1
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('original', type=Path, help='Original Lean repository at 40e56bab.')
parser.add_argument('manuscript', type=Path, help='sec5_auxiliary.tex at b50dae1a.')
args = parser.parse_args()
manifest = Path(__file__).resolve().parents[1] / 'evidence' / 'endpoint-primary-sources.tsv'
with manifest.open() as f:
    rows = list(csv.DictReader(f, delimiter='\t'))
for row in rows:
    original = row['repository'] == 'leanprover-community/riemann-hypothesis'
    path = args.original / row['path'] if original else args.manuscript
    data = path.read_bytes()
    blob = sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()
    if blob != row['git_blob'] or not 1 <= int(row['first_line']) <= int(row['last_line']) <= len(data.splitlines()):
        raise ValueError(f"Blob or range mismatch in {row['path']}")
print(f'{len(rows)} cited external ranges agree with the original Git blob IDs and file lengths.')
