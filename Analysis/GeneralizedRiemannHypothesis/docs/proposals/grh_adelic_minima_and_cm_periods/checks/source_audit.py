#!/usr/bin/env python3
"""Audit file hashes, import paths, declaration intervals, and proposals in a ProveIt checkout."""
from argparse import ArgumentParser
from collections import deque
from hashlib import sha1
from pathlib import Path
import re

def git_blob(data):
    return sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()

def main():
    cli=ArgumentParser(description=__doc__)
    cli.add_argument('source', type=Path, help='path to Lean/grh/src')
    cli.add_argument('proposals', type=Path, help='path to docs/proposals')
    args=cli.parse_args()
    files={'.'.join(p.relative_to(args.source).with_suffix('').parts): p for p in args.source.rglob('*.lean')}
    bodies={m:p.read_text() for m,p in files.items()}
    imports={m:[n for n in re.findall(r'^\s*(?:public\s+)?import\s+([\w.]+)',s,re.M) if n in files] for m,s in bodies.items()}
    pred={'Main':None}
    todo=deque(pred)
    while todo:
        here=todo.popleft()
        for there in imports[here]:
            if there not in pred:
                pred[there]=here
                todo.append(there)
    print('Local modules reachable by imports from Main:',len(pred))
    for name in ['Lib.Adelic.Reduction.MinkowskiTheorems','Lib.CM.KroneckerLimit',
                 'Lib.Adelic.AutomorphicForms.Cuspidality','Lib.Adelic.Reduction.FiniteVolume',
                 'New.Spanning.RemainingTerms.SiegelLemma','Lib.CM.ChowlaSelberg']:
        path=[name]
        while (parent:=pred[path[-1]]) is not None: path.append(parent)
        body=bodies[name]
        print('\n',name,'| git blob',git_blob(files[name].read_bytes()),'| lines',len(body.splitlines()))
        print('  '+' → '.join(reversed(path)))
    for token in ['minkowski_second_theorem','exists_basis_frameLength_le_two_zpow',
                  'sum_norm_sq_mulVec_lt_of_blockTriangular','frameLength_sq',
                  'frameLength_sq_lt_of_blockTriangular','norm_det_eq_of_orthonormal_inv_mul',
                  'norm_det_sq_eq_of_orthonormal_inv_mul','ideleAbs_det_mul_prod_eq',
                  'ideleAbs_det_mul_prod_le_of_le_frameLength','kronecker_limit',
                  'norm_rpow_sub_rpow_le','meanError','tsum_meanError_one']:
        print('\nMentions of',token,'(including comments)')
        pattern=re.compile(r'(?<![\w])'+token+r'(?![\w])')
        for m,s in bodies.items():
            if pattern.search(s):
                hits=[str(i) for i,line in enumerate(s.splitlines(),1) if pattern.search(line)]
                print(' ',m,','.join(hits))
    print('\nProposal directories and TeX counts')
    for p in sorted(args.proposals.iterdir()):
        if p.is_dir():print(' ',p.name,len(list(p.rglob('*.tex'))))
if __name__=='__main__':
    main()
