#!/usr/bin/env python3
"""Audit old source intervals and check remaining literal declaration references.

Pass the src directory under Lean/grh, from the revision recorded below. The
scan uses word boundaries and removes Lean comments. It is a source-use audit,
not Lean's transitive proof-term dependency oracle.
"""
import argparse
from collections import defaultdict
from hashlib import sha1
from pathlib import Path
import re

DIRECTORY = "Lib/Adelic/TraceFormula"
# Each endpoint is an inclusive, one-based physical line number.
INTERVALS = {
    "LineCount": [(120,245,"coordinate fibre counts")],
    "LineStabiliser": [(323,400,"updateRow/updateCol representatives"),
                       (436,440,"lineTranslate definition"),
                       (469,523,"transport vector-labelled representatives"),
                       (559,692,"translate averages and explicit Hecke sums"),
                       (703,715,"product proof body"),
                       (732,745,"adjoint proof body")],
}
BLOBS = {"LineCount": "13a7afedaee91d87d7163bcda653bff869b1432c",
         "LineStabiliser": "79d2cc52a7c8609dbc41ebbbd7e8ddd853a48fb4"}

def uncomment(text):
    """Preserve each newline and skip line comments, nested block comments and strings."""
    i = depth = 0
    string = False
    while i < len(text):
        c = text[i]
        pair = text[i:i+2]
        if c == '\n':
            yield '\n'
        elif depth:
            if pair == '/-':
                depth += 1
                i += 1
            elif pair == '-/':
                depth -= 1
                i += 1
        elif string:
            if c == '\\':
                i += 1
            elif c == '"':
                string = False
        elif pair == '/-':
            yield ' '
            depth = 1
            i += 1
        elif pair == '--':
            i = text.find('\n', i)
            if i == -1:
                return
            continue
        elif c == '"':
            string = True
        else:
            yield c
        i += 1

def main(src):
    paths = {}
    symbols = set()
    total = [0,0,0]
    print("file\tlines\tphysical\tcode-bearing\tdeclarations\trole")
    for module,ranges in INTERVALS.items():
        f = src / DIRECTORY / (module + ".lean")
        content = f.read_bytes()
        assert sha1(b"blob " + str(len(content)).encode() + b"\0" + content).hexdigest() == BLOBS[module]
        lines = ''.join(uncomment(content.decode())).splitlines()
        skip = paths[f] = set()
        for start,end,note in ranges:
            skip.update(range(start,end+1))
            block = lines[start-1:end]
            decls = re.findall(r'^(?:lemma|theorem|def)\s+(\w+)', '\n'.join(block), re.M)
            symbols.update(decls)
            values = [len(block),sum(bool(s.strip()) for s in block),len(decls)]
            total = [x+y for x,y in zip(total, values)]
            print(f'{module}\t{start}-{end}\t' + '\t'.join(map(str,values)) + '\t' + note)
    print('total\t\t' + '\t'.join(map(str,total)))
    pattern = re.compile(r'\b(?:' + '|'.join(sorted(map(re.escape,symbols))) + r')\b')
    hits = defaultdict(list)
    files = list(src.rglob('*.lean'))
    for f in files:
        raw = f.read_text()
        if not pattern.search(raw):
            continue
        skip = paths.get(f,set())
        for i,line in enumerate(''.join(uncomment(raw)).splitlines(),1):
            if i not in skip:
                for m in pattern.finditer(line):
                    hits[m.group()].append((str(f.relative_to(src)),i))
    for name, matches in sorted(hits.items()):
        print(name, matches)
    print(f"Other references to the {len(symbols)} candidate names: {sum(map(len,hits.values()))}; searched {len(files)} src modules.")
    assert not hits

if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("src",type=Path)
    main(parser.parse_args().src)
