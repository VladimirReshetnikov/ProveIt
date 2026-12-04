"""Deterministic review probes; leaves the pinned CDFR source unchanged."""
from pathlib import Path
import json
import random
import string
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'sources/content_defined_fingerprint_rope/src'))
import cdfr

R = cdfr.ContentDefinedFingerprintRope

def flatten_probe():
    rows = []
    original = cdfr._flatten_to_height
    for p in (10, 12, 14, 16, 18):
        text = ''.join(random.Random(9100+p).choices(string.ascii_letters, k=2**p))
        long = R.from_str(text)
        short = R.from_str(text[:64])
        count = [0]
        def instrument(node, height):
            count[0] += 1
            return original(node, height)
        cdfr._flatten_to_height = instrument
        got = short.lcp(long)
        assert got == 64
        lcp_calls = count[0]
        count[0] = 0
        hunks = short.content_diff(long)
        diff_calls = count[0]
        cdfr._flatten_to_height = original
        # A valid one-hunk diff may conservatively include unchanged text.
        assert len(hunks) == 1, hunks
        (l1,r1),(l2,r2) = hunks[0]
        assert text[:64][:l1] == text[:l2]
        assert text[:64][:l1] + text[l2:r2] + text[:64][r1:] == text
        rows.append(dict(n=len(text), short_length=64, short_height=short.height(),
                         long_height=long.height(), lcp=got, lcp_flatten_visits=lcp_calls,
                         diff_flatten_visits=diff_calls, diff_hunks=len(hunks), hunks=hunks))
    return rows

def power_probe():
    rows = []
    for p in (10,12,14,16,18):
        cdfr._POW1[:] = [1]
        cdfr._POW2[:] = [1]
        rope = R.from_str('a'*(2**p))
        before = len(cdfr._POW1)
        doubled = rope.concat(rope)
        after = len(cdfr._POW1)
        assert len(doubled) == 2*len(rope)
        rows.append(dict(n=len(rope), powers_before=before, powers_after=after,
                         new_entries_each_table=after-before))
    return rows

def split_probe():
    rows = []
    left = cdfr._peel_left_edge
    right = cdfr._peel_right_edge
    for p in (10,12,14,16,18):
        rope = R.from_str('a'*(2**p))
        calls = [0,0]
        def left_count(node, height):
            r = left(node,height)
            calls[0] += len(r[0])
            calls[1] += 1
            return r
        def right_count(node, height):
            r = right(node,height)
            calls[0] += len(r[0])
            calls[1] += 1
            return r
        cdfr._peel_left_edge, cdfr._peel_right_edge = left_count, right_count
        ranks = [random.Random(78+i).randrange(1,len(rope)) for i in range(32)]
        maximum = (-1,-1,-1)
        for rank in ranks:
            calls[:] = [0,0]
            a,b = rope.split(rank)
            assert len(a) == rank and len(b) == len(rope)-rank
            maximum = max(maximum,(calls[0],calls[1],rank))
        cdfr._peel_left_edge,cdfr._peel_right_edge = left,right
        rows.append(dict(n=len(rope), height=rope.height(), peel_levels=maximum[0],
                         peel_calls=maximum[1], rank=maximum[2]))
    return rows

if __name__ == '__main__':
    result = dict(status='passed', interpretation='Counts are implementation diagnostics, not timing benchmarks.',
                  unequal_height_queries=flatten_probe(), power_cache=power_probe(), split=split_probe())
    out = ROOT / 'analysis/tests/cdfr_independent_probes.json'
    out.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))
