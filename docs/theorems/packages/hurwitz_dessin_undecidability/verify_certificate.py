#!/usr/bin/env python3
"""Exhaustive certificate for the fixed (2,3,7) monodromy lift.

Python 3, standard library only. No random search is performed. The matrix
representatives, edge numbering and face numbering are specified in paper.tex.
The certificate proves the pair-isolation condition in the free group on x,y,
so it works after substituting ANY two permutations for x,y.
"""
from collections import deque, Counter
from itertools import product
from pathlib import Path
import json, argparse

P = 13
CYCLES = (
    (60,70,137,1,26,125,85,7,114,95,48,3,81,27,102,108),
    (111,39,150,37,23,59,129,89,131,11,122,21,100,72,145,18,127),
)
EDGE_CYCLES = (
    (126,508,97,304,446,243,7,399,82,210,524,3,384,363,89,364),
    (190,492,37,336,104,59,238,222,94,200,251,21,151,412,288,248,343),
)

def norm(x):
    x = tuple(t % P for t in x)
    return min(x, tuple(-t % P for t in x))

def mul(x, y):
    a,b,c,d=x; e,f,g,h=y
    return norm((a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h))

def inv(x):
    a,b,c,d=x
    return norm((d,-b,-c,a))

I=norm((1,0,0,1))
AA=norm((0,1,12,0))
BB=norm((1,2,5,11))
Q=sorted({norm((a,b,c,d)) for a,b,c,d in product(range(P),repeat=4)
          if (a*d-b*c)%P==1})
IDX={x:i for i,x in enumerate(Q)}
N=len(Q); ROOT=IDX[I]
A=[IDX[mul(x,AA)] for x in Q]
B=[IDX[mul(x,BB)] for x in Q]
BI=[B[B[i]] for i in range(N)]
AB=[B[A[i]] for i in range(N)]
E=sorted({tuple(sorted((i,A[i]))) for i in range(N)})
EI={e:i for i,e in enumerate(E)}
AT=[EI[tuple(sorted((i,A[i])))] for i in range(N)]

def cycles_of(perm):
    seen=set(); out=[]
    for i in range(len(perm)):
        if i in seen: continue
        c=[]; j=i
        while j not in seen:
            seen.add(j); c.append(j); j=perm[j]
        assert j==i
        out.append(c)
    return out

F=cycles_of(AB)
FI=[-1]*N
for i,face in enumerate(F):
    for u in face: FI[u]=i

def reach(blocked):
    """Return BFS tree on the Cayley graph with selected undirected a-edges removed."""
    prev={ROOT:None}; todo=deque([ROOT])
    while todo:
        u=todo.popleft()
        adj=[(B[u],'b'),(BI[u],'B')]
        if AT[u] not in blocked: adj.insert(0,(A[u],'a'))
        for v,w in adj:
            if v not in prev: prev[v]=(u,w);todo.append(v)
    return prev

def path(prev,v):
    out=[]
    while v!=ROOT:
        v,c=prev[v];out.append(c)
    return ''.join(reversed(out))

def inverse_word(word):
    return ''.join({'a':'a','b':'B','B':'b'}[c] for c in reversed(word))

def free_reduce(word):
    out=[]
    for c in word:
        if out and out[-1]==c.swapcase():out.pop()
        else:out.append(c)
    return ''.join(out)

# Orient dual cycles and assign x, x^-1, y, y^-1 to a-edges.
LABEL=['']*N
ORIENTED=[]
for fcycle, ecycle, letter in zip(CYCLES,EDGE_CYCLES,'xy'):
    assert len(fcycle)==len(ecycle)==len(set(fcycle))==len(set(ecycle))
    oriented=[]
    for j,e in enumerate(ecycle):
        u,v=E[e]
        if FI[u]!=fcycle[j]:u,v=v,u
        assert FI[u]==fcycle[j] and FI[v]==fcycle[(j+1)%len(fcycle)]
        assert A[u]==v and A[v]==u and not LABEL[u] and not LABEL[v]
        LABEL[u]=letter;LABEL[v]=letter.upper();oriented.append((e,u,v))
    ORIENTED.append(oriented)
MARKS=set(sum(EDGE_CYCLES,()))
assert len(MARKS)==sum(map(len,EDGE_CYCLES))
assert not(set(CYCLES[0])&set(CYCLES[1]))

def follow(start,word):
    """Evaluate word as a right walk, accumulating abstract free-group voltages."""
    j=start; labels=[]
    for c in word:
        if c=='a':labels.extend(LABEL[j]);j=A[j]
        elif c=='b':j=B[j]
        elif c=='B':j=BI[j]
        else:raise ValueError(c)
    return j,free_reduce(labels)

def verify():
    assert N==1092 and len(E)==546 and len(F)==156
    assert all(len(c)==2 for c in cycles_of(A))
    assert all(len(c)==3 for c in cycles_of(B))
    assert all(len(c)==7 for c in F)
    assert len(reach(set()))==N  # generation of Q by a,b
    # All defining triangle relations, checked symbolically at every starting layer.
    for q in range(N):
        for w in ('aa','bbb','ab'*7):assert follow(q,w)==(q,'')
    # For q != 1, find words w_x,w_y in ker(Delta -> Q) which give
    # x,y respectively at layer 1 and the identity at layer q.
    entries=[]; sizes=[]; lens=[]
    for q in range(N):
        if q==ROOT:continue
        iq=inv(Q[q])
        shift=set()
        for e in MARKS:
            u,v=E[e]
            shift.add(EI[tuple(sorted((IDX[mul(iq,Q[u])],IDX[mul(iq,Q[v])])))])
        prev=reach(MARKS|shift);sizes.append(len(prev));words={}
        for letter,oriented in zip('xy',ORIENTED):
            eligible=[(e,u,v) for e,u,v in oriented if e not in shift and u in prev and v in prev]
            assert eligible, ('no separating edge',q,letter)
            e,u,v=min(eligible,key=lambda t:len(path(prev,t[1]))+len(path(prev,t[2])))
            w=path(prev,u)+'a'+inverse_word(path(prev,v))
            assert follow(ROOT,w)==(ROOT,letter)
            assert follow(q,w)==(q,'')
            lens.append(len(w));words[letter]={'edge':e,'word':w}
        entries.append({'q_index':q,'q_matrix':Q[q],'reachable':len(prev),'witnesses':words})
    summary={
        'field_prime':P,'group_order':N,'a_matrix':AA,'b_matrix':BB,
        'identity_index':ROOT,'a_edges':len(E),'faces':len(F),
        'genus':1+N//84,'cycle_lengths':[len(c) for c in CYCLES],
        'marked_edges':len(MARKS),'nonidentity_layers_checked':len(entries),
        'isolating_words_checked':len(lens),
        'triangle_relation_checks':3*N,
        'minimum_reachable_vertices':min(sizes),'maximum_reachable_vertices':max(sizes),
        'reachable_histogram':dict(sorted(Counter(sizes).items())),
        'shortest_word':min(lens),'longest_word':max(lens),
        'all_checks_passed':True,
    }
    return {'summary':summary,'dual_cycles':CYCLES,'edge_cycles':EDGE_CYCLES,'witnesses':entries}

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path,default=Path(__file__).with_name('certificate.json'))
    args=parser.parse_args()
    cert=verify()
    args.output.write_text(json.dumps(cert,indent=2)+'\n')
    print(json.dumps(cert['summary'],indent=2))
