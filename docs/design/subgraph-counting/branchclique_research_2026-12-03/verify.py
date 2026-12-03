"""Deterministic differential and adversarial branch tests."""
from branchclique import BranchClique
from itertools import combinations
from math import prod
from random import Random
import json


def brute_total(B):
    return sum(prod(B[i][j] for i,j in combinations(S,2))
               for S in combinations(range(len(B)),4))


def brute_potential(B,u,v):
    return sum(B[u][x]*B[v][x]*B[u][y]*B[v][y]*B[x][y]
               for x,y in combinations([a for a in range(len(B)) if a not in (u,v)],2))


def run_case(name,n,b,k,steps,policy,weighted=False,dense=False,seed=0):
    rng=Random(seed)
    B=[[0]*n for _ in range(n)]
    if dense:
        for i,j in combinations(range(n),2):
            B[i][j]=B[j][i]=rng.choice([-2,-1,0,1,2]) if weighted else 1
    S=BranchClique(n,b,k,B)
    matrices=[B]
    pairs=list(combinations(range(n),2))
    last=0
    for step in range(steps):
        parent,edge=policy(step,last,S,rng,pairs)
        i,j=edge
        old=matrices[parent][i][j]
        value=rng.randint(-3,3) if weighted else 1-old
        new=S.assign(parent,i,j,value)
        if value==old:
            assert new==parent
        else:
            C=[row[:] for row in matrices[parent]]
            C[i][j]=C[j][i]=value
            assert new==len(matrices)
            matrices.append(C)
        last=new
        assert S.count(new)==brute_total(matrices[new])
        assert S.fork(parent)==parent
        # Revisit arbitrary historical states during construction.
        check=rng.randrange(len(matrices))
        u,v=rng.choice(pairs)
        assert S.potential(check,u,v)==brute_potential(matrices[check],u,v)
        if step%31==0:
            S.audit()
    checks=0
    for ver,C in enumerate(matrices):
        assert S.count(ver)==brute_total(C)
        for i,j in pairs:
            assert S.weight(ver,i,j)==C[i][j]
            assert S.potential(ver,i,j)==brute_potential(C,i,j)
            checks+=1
    return dict(case=name, all_pair_checks=checks, **S.audit())


def chain(step,last,S,rng,pairs): return last,rng.choice(pairs)
def star(step,last,S,rng,pairs): return 0,rng.choice(pairs)
def random_branch(step,last,S,rng,pairs):
    return rng.randrange(len(S.versions)),rng.choice(pairs)
def hot(step,last,S,rng,pairs):
    return last,(0,1+(step%(S.n-1)))
def comb(step,last,S,rng,pairs):
    # Frequently reuse a deep ancestor, including pending checkpoint subtrees.
    parent=last if step%4 else rng.randrange(max(1,len(S.versions)//2),len(S.versions)) if len(S.versions)>1 else 0
    return parent,rng.choice(pairs)
def replay(step,last,S,rng,pairs):
    if step<11: return last,(0,1+(step%(S.n-1)))
    if step%3==0: return min(10,len(S.versions)-1),(0,1)
    if step%3==1: return last,(0,2)
    return last,(1,2)

def siblings(step,last,S,rng,pairs):
    # Adversary fans out just before a global trigger and revisits siblings.
    if step<9: return last,pairs[step%len(pairs)]
    if step%4==0: return min(9,len(S.versions)-1),rng.choice(pairs)
    return last,rng.choice(pairs)


def main():
    cases=[
      ('empty-chain',6,4,2,100,chain,False,False,1),
      ('complete-chain',7,6,3,85,chain,False,True,2),
      ('star',6,3,2,100,star,False,False,3),
      ('hot-endpoint',7,15,2,125,hot,False,True,4),
      ('random-weighted',6,4,2,170,random_branch,True,True,5),
      ('comb-weighted',7,7,2,160,comb,True,True,6),
      ('repeated-forks',6,9,2,155,replay,False,False,7),
      ('sibling-fanout',6,5,2,170,siblings,False,True,8),
      ('unit-radii',5,1,1,70,comb,True,False,9),
      ('two-vertices',2,3,1,60,chain,True,True,10),
      ('local-radius-larger-than-global',5,2,7,100,comb,False,True,11),
    ]
    results=[run_case(*case) for case in cases]
    # Exercise every labeled simple graph on five vertices in Gray-code order.
    n=5; pairs=list(combinations(range(n),2)); S=BranchClique(n,17,4)
    B=[[0]*n for _ in range(n)]; last=0; prev=0; checks=0
    for t in range(1<<len(pairs)):
        mask=t^(t>>1)
        if t:
            bit=(mask^prev).bit_length()-1; i,j=pairs[bit]
            B[i][j]=B[j][i]=1-B[i][j]
            last=S.toggle(last,i,j)
        prev=mask
        assert S.count(last)==brute_total(B)
        for u,v in pairs:
            assert S.potential(last,u,v)==brute_potential(B,u,v)
            checks+=1
    results.append(dict(case='all-1024-five-vertex-graphs',all_pair_checks=checks,**S.audit()))
    # One vertex and no-op identity are boundary cases.
    one=BranchClique(1,1,1); assert one.count(0)==0 and one.fork(0)==0
    z=BranchClique(3,2,1); assert z.assign(0,0,1,0)==0 and len(z.versions)==1
    summary=dict(status='PASS',cases=len(results),accepted_updates=sum(r['versions'] for r in results),
                 all_pair_checks=sum(r['all_pair_checks'] for r in results),
                 global_jobs=sum(r['global_started'] for r in results),
                 local_jobs=sum(r['local_started'] for r in results),
                 pending_global=sum(r['pending_global'] for r in results),
                 pending_local=sum(r['pending_local'] for r in results),
                 results=results)
    print(json.dumps(summary,indent=2))

if __name__=='__main__': main()
