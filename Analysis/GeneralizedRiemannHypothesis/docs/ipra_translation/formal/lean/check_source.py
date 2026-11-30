"""Compare the retained source lines against a local checkout at the pin."""
import hashlib
import json
from pathlib import Path
import sys


def verify_sources(checkout):
    here = Path(__file__).resolve().parent
    meta = json.loads((here / 'source-ranges.json').read_text())
    local = (here / meta['file']).read_bytes().splitlines(keepends=True)
    for item in meta['ranges']:
        data = (checkout / item['path']).read_bytes()
        digest = hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()
        if digest != item['git_blob_sha1']:
            raise ValueError('unexpected source blob: ' + item['path'])
        a, b = item['source_lines']
        i, j = item['local_lines']
        excerpt = b''.join(data.splitlines(keepends=True)[a-1:b])
        if excerpt != b''.join(local[i-1:j]):
            raise ValueError('retained text differs: ' + item['path'])
        if hashlib.sha256(excerpt).hexdigest() != item['excerpt_sha256']:
            raise ValueError('excerpt digest differs: ' + item['path'])
    print('All seven upstream source ranges match exactly.')


if __name__ == '__main__':
    if len(sys.argv) != 2:
        raise SystemExit('Usage: python3 check_source.py /path/to/pinned/ProveIt')
    verify_sources(Path(sys.argv[1]))
