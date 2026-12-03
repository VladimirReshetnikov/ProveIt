from census import Census,NAMES,EDGES,CLASSES,M
from itertools import combinations
from random import Random
import json


def brute(B):
    induced=[0]*11; non=[0]*11
    for s in combinations(range(len(B)),4):
        mask=sum(1<<t for t,(i,j) in enumerate(EDGES) if B[s[i]][s[j]])
        induced[CLASSES[mask]]+=1
        sub=mask
        while True:
            non[CLASSES[sub]]+=1
            if sub==0: break
            sub=(sub-1)&mask
    return dict(zip(NAMES,induced)),dict(zip(NAMES,non))


def verify(S,v,B):
    a,b=brute(B)
    assert S.induced(v)==a,(v,S.induced(v),a)
    assert S.noninduced(v)==b


def main():
    n=5; B=[[0]*n for _ in range(n)]; S=Census(n,11,3)
    pairs=list(combinations(range(n),2)); last=0; prev=0
    for t in range(1<<len(pairs)):
        g=t^(t>>1)
        if t:
            i,j=pairs[(g^prev).bit_length()-1]
            B[i][j]=B[j][i]=1-B[i][j]
            last=S.toggle(last,i,j)
        prev=g
        verify(S,last,B)
    S.cliques.audit()
    rng=Random(20261203); n=7
    B=[[0]*n for _ in range(n)]
    for i,j in combinations(range(n),2): B[i][j]=B[j][i]=rng.randrange(2)
    R=Census(n,8,2,B); history=[B]
    for t in range(160):
        p=rng.randrange(len(history)); i,j=rng.sample(range(n),2)
        A=[row[:] for row in history[p]]
        A[i][j]=A[j][i]=1-A[i][j]
        v=R.toggle(p,i,j); assert v==len(history); history.append(A)
        verify(R,v,A)
        p=rng.randrange(len(history)); verify(R,p,history[p])
    for v,B in enumerate(history): verify(R,v,B)
    R.cliques.audit()
    print(json.dumps(dict(status='PASS',gray_graphs=1024,branch_versions=len(history),
                          profiles_checked=1024+2*160+len(history),incidence_matrix=M),indent=2))

if __name__=='__main__': main()
