"""Verify pinned input blobs and the addendum's source line ranges in a clean checkout."""
import argparse
import csv
import hashlib
from pathlib import Path

def rows(path):
    with path.open(encoding='utf-8', newline='') as source:
        return list(csv.DictReader(source, delimiter='\t'))

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('checkout', type=Path, help='root of a ProveIt checkout')
    args = parser.parse_args()
    grh = args.checkout / 'Analysis' / 'GeneralizedRiemannHypothesis'
    evidence = Path(__file__).resolve().parent.parent / 'evidence'
    manifest = rows(evidence / 'source-blobs.tsv')
    for row in manifest:
        path = grh / row['path_from_GRH']
        data = path.read_bytes()
        digest = hashlib.sha1(b'blob ' + str(len(data)).encode('ascii') + b'\0' + data).hexdigest()
        if digest != row['git_blob']:
            raise SystemExit(f'Git blob mismatch for {path}')
    locations = rows(evidence / 'new-source-citations.tsv')
    for row in locations:
        lines = (grh / row['source_path']).read_text(encoding='utf-8').splitlines()
        if not 1 <= int(row['start']) <= int(row['end']) <= len(lines):
            raise SystemExit(f'Line range outside {row["source_path"]}')
    print(f'Validated {len(manifest)} input blobs and {len(locations)} source ranges.')

if __name__=='__main__':
    main()
