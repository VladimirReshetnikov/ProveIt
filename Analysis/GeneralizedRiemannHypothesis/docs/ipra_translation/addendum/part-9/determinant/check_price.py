"""Check a rational global frame change and the complementary-minor identity."""
from fractions import Fraction as Q
from itertools import combinations, permutations
from math import prod

def det(a):
    return sum((-1)**sum(pi[i]>pi[j] for i in range(len(a)) for j in range(i+1,len(a)))*
               prod(a[i][pi[i]] for i in range(len(a))) for pi in permutations(range(len(a))))

def mm(a,b):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]

def minor(a,rs,cs):
    return det([[a[i][j] for j in cs] for i in rs])

def complement(ids,n):return tuple(i for i in range(n) if i not in ids)

def inverse(a):
    n=len(a)
    return [[Q((-1)**(i+j)*minor(a,complement([j],n),complement([i],n)),det(a))
             for j in range(n)] for i in range(n)]

G=[[4,-40,0],[-40,409,0],[0,0,25]]
T=[[1,10,0],[0,1,0],[0,0,1]]
D=mm(list(zip(*T)),mm(G,T))
assert D==[[4,0,0],[0,9,0],[0,0,25]] and det(T)==1 and det(G)==900
assert minor(D,[0,1],[0,1])==36 and Q(900,438)<Q(900,38)<Q(900,25)==36
tests=0
for a in [G,T,[[1,0,2,3],[2,-1,0,0],[3,2,1,1],[0,3,4,1]]]:
    b=inverse(a); n=len(a)
    for k in range(n+1):
        for r in combinations(range(n),k):
            for c in combinations(range(n),k):
                assert det(a)*minor(b,r,c)==(-1)**(sum(r)+sum(c))*minor(a,complement(c,n),complement(r,n))
                tests+=1
print(f'{tests} signed complementary-minor identities. Squared price 36 is attained.')
