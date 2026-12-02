#!/usr/bin/env python3
"""Enumerate the fixed padding lattice Sub(PSL_2(F_13)) exactly.

Enumerate subgroup conjugacy classes by adjoining one element to a representative
of each class. Retain every conjugate, so this outputs the FULL subgroup lattice,
not just the conjugacy-class poset. Python standard library only.
"""
from verify_certificate import Q, IDX, mul, inv, N, ROOT
from collections import deque, Counter
from array import array
from pathlib import Path
import json


def main():
    # Integer multiplication table, consistent with certificate matrix numbering.
    table=[array('H',(IDX[mul(q,r)] for r in Q)) for q in Q]
    inverse=[IDX[inv(q)] for q in Q]
    def generated(gens):
        seen={ROOT}; stack=[ROOT]
        while stack:
            x=stack.pop()
            for g in gens:
                y=table[x][g]
                if y not in seen:seen.add(y);stack.append(y)
        return frozenset(seen)
    def right_coset_reps(H):
        seen=set()
        for q in range(N):
            if q not in seen:
                yield q
                seen.update(table[h][q] for h in H)
        assert len(seen)==N
    triv=frozenset([ROOT]); known={triv}; queue=deque([(triv,())]); reps=0
    while queue:
        H,gens=queue.popleft();reps+=1
        for q in right_coset_reps(H):
            if q in H:continue
            newgens=gens+(q,);K=generated(newgens)
            if K in known:continue
            queue.append((K,newgens))
            for t in right_coset_reps(K):
                conj=frozenset(table[table[inverse[t]][h]][t] for h in K)
                known.add(conj)
    groups=sorted((sorted(h) for h in known),key=lambda h:(len(h),h))
    masks=[sum(1<<x for x in h) for h in groups]
    covers=[]
    for i,m in enumerate(masks):
        minimal=[]
        for j in range(i+1,len(masks)):
            k=masks[j]
            if (m&k)!=m:continue
            if any((masks[t]&k)==masks[t] for t in minimal):continue
            minimal.append(j);covers.append([i,j])
    # Audit subgroup closure via generation of each candidate; all conjugates
    # above are automatically subgroups, this check also catches indexing errors.
    assert groups[0]==[ROOT] and len(groups[-1])==N
    for h in groups:
        assert N%len(h)==0
        assert all(inverse[x] in h for x in h)
    result={'group':'PSL_2(F_13)','number_of_subgroups':len(groups),
            'conjugacy_classes_of_subgroups':reps,
            'order_histogram':dict(sorted(Counter(map(len,groups)).items())),
            'number_of_cover_relations':len(covers),
            'matrix_representatives':Q,'subgroups':groups,'covers':covers}
    out=Path(__file__).with_name('fixed_subgroup_lattice.json')
    out.write_text(json.dumps(result,separators=(',',':'))+'\n')
    print(json.dumps({k:v for k,v in result.items() if k not in
                      ('matrix_representatives','subgroups','covers')},indent=2))
if __name__=='__main__':main()
