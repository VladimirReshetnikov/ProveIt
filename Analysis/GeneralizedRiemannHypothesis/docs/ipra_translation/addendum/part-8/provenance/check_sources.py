"""Verify the working bytes of the primary cited sources against their Git blob IDs."""
import hashlib
from pathlib import Path
import sys

here=Path(__file__).resolve().parent
root=Path(sys.argv[1]).resolve()
rows=(here/'source-blobs.tsv').read_text().splitlines()[1:]
for row in rows:
    expected, path=row.split('\t')
    data=(root/path).read_bytes()
    digest=hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
    if digest!=expected:
        raise ValueError(path)
print(f"PASS: {len(rows)} primary source files match the recorded Git blobs.")
