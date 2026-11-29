#!/usr/bin/env python3
"""Pinned lexical source audit; this is not a Lean dependency or build check."""
from pathlib import Path
import argparse, hashlib, json, re

PIN = '9f4baafefb9e7b63eddc520f55747daf0ed20623'
TARGET = Path('Lib/ClassField/Global/CMSplittingCharacters.lean')
EXPECTED_SHA256 = 'ad1ffd24e966261cc22d81e0c392db5a03868e5c6ecc7ac0e8ca09766aba36f7'
NAMES = [
    'IsRealTimesNorm', 'quadraticIdeleChar',
    'exists_quadraticIdeleChar_eq_neg_one',
    'star_eq_of_star_principalIdele_mul_norm',
    'upsilon_eq_one_of_isRealTimesNorm', 'exists_signs_of_upsilon_eq_one',
    'isRealTimesNorm_of_finPart_eq_one', 'isRealTimesNorm_of_upsilon_eq_one',
    'upsilon_eq_quadraticIdeleChar',
]
REGIONS = [(334, 345, 'remove'), (359, 424, 'remove'),
           (435, 555, 'remove'), (562, 581, 'rewrite_local_consumer')]

def strip_comments_strings(s):
    out, i, depth, in_string = [], 0, 0, False
    while i < len(s):
        if depth:
            if s[i:i+2] == '/-': depth += 1; i += 2
            elif s[i:i+2] == '-/': depth -= 1; i += 2
            else:
                if s[i] == '\n': out.append('\n')
                i += 1
        elif in_string:
            if s[i] == '\\': out.extend('  '); i += 2
            elif s[i] == '"': in_string = False; out.append(' '); i += 1
            else: out.append('\n' if s[i] == '\n' else ' '); i += 1
        elif s[i:i+2] == '/-': depth = 1; i += 2
        elif s[i:i+2] == '--':
            j = s.find('\n', i)
            i = len(s) if j < 0 else j
        elif s[i] == '"': in_string = True; out.append(' '); i += 1
        else: out.append(s[i]); i += 1
    return ''.join(out)

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('src', type=Path)
    ap.add_argument('--output', type=Path)
    args = ap.parse_args()
    p = args.src / TARGET
    observed_hash = hashlib.sha256(p.read_bytes()).hexdigest()
    if observed_hash != EXPECTED_SHA256:
        raise SystemExit(f'Expected pinned source hash {EXPECTED_SHA256}; found {observed_hash}')
    raw = p.read_text()
    lines = strip_comments_strings(raw).splitlines()
    regions = [dict(start=a, end=b, disposition=d, physical_lines=b-a+1,
                    nonblank_code_lines=sum(bool(x.strip()) for x in lines[a-1:b]))
               for a,b,d in REGIONS]
    patterns = {n: re.compile(r'(?<![\w])'+re.escape(n)+r'(?![\w])') for n in NAMES}
    references = {n: [] for n in NAMES}
    files = sorted(args.src.rglob('*.lean'))
    for q in files:
        if q == p: continue
        text = q.read_text()
        possible = [n for n, pat in patterns.items() if pat.search(text)]
        if not possible: continue
        code = strip_comments_strings(text)
        for n in possible:
            for number, line in enumerate(code.splitlines(), 1):
                if patterns[n].search(line):
                    references[n].append(dict(path=str(q.relative_to(args.src)), line=number))
    result = dict(
        pin=PIN, source=str(TARGET), sha256=hashlib.sha256(p.read_bytes()).hexdigest(),
        source_files_scanned=len(files), replacement_regions=regions,
        total_gross_physical_lines=sum(x['physical_lines'] for x in regions),
        total_gross_nonblank_code_lines=sum(x['nonblank_code_lines'] for x in regions),
        removed_declarations=NAMES, external_code_references=references,
        retained_helpers={
            'exists_eq_principalIdele_mul_mul_star_of_star_eq':
                'Lib/GaloisRep/BaseChange/GlobalRoot.lean:172',
            'exists_sign_principalIdele_mul_norm_eq_one':
                'Lib/Adelic/TraceFormula/ChangingSigns.lean:278',
            'prod_Φ_pos_of_principalIdele_mul_norm_eq_one':
                'CMSplittingCharacters.lean:655',
            'val_fst_apply_ne_zero': 'CMSplittingCharacters.lean:659,681',
            'ofReal_div_norm_eq_of_sign': 'retained for new finite symbol adapter',
        },
        scope='Lexical scan after removing nested comments and strings. No Lean build or elaborated dependency analysis.',
        savings='Gross old source surface only; subtract new code before reporting net reduction.',
    )
    rendered = json.dumps(result, ensure_ascii=False, indent=2)+'\n'
    if args.output: args.output.write_text(rendered)
    print(rendered)

if __name__ == '__main__': main()
