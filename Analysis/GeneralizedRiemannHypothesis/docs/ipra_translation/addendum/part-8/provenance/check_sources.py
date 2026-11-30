"""Verify the pinned sources against an existing checkout, without modifying it."""
import csv
import hashlib
from pathlib import Path
import sys

report = Path(__file__).resolve().parent
if len(sys.argv) != 2:
    raise SystemExit("Usage: python3 provenance/check_sources.py /path/to/ProveIt")
root = Path(sys.argv[1])
rows = list(csv.DictReader((report/"source-blobs.tsv").open(), delimiter="\t"))
for row in rows:
    data = (root/row["path"]).read_bytes()
    actual = hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()
    if actual != row["git_blob"]:
        raise SystemExit("Source mismatch: "+row["path"])
print(f"Matched {len(rows)} source blobs to the report's pinned revision.")
