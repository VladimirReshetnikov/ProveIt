"""Differential semantics tests. Run with python3 verify.py."""
from forkcycle import ForkCycle, read, write, memory_keys
from itertools import combinations, product
from random import Random


def cycle_sets(n,edges):
    e=set(edges); result=set()
    for a,b,c,d in combinations(range(n),4):
        for order in ((a,b,c,d),(a,b,d,c),(a,c,b,d)):
            cyc=frozenset(tuple(sorted((order[i],order[(i+1)%4]))) for i in range(4))
            if cyc<=e: result.add(cyc)
    return result

def check(ar,v,edges):
    assert ar.edges(v)==edges
    assert ar.count(v)==len(cycle_sets(ar.n,edges))
    assert set(memory_keys(v.state.memory,ar.h))=={ar._key(*e) for e in edges}
    assert v.state.size==len(edges)

n=5; all_edges=list(combinations(range(n),2)); ar=ForkCycle(n)
versions={0:ar.empty}; sets={0:set()}; cycles={0:set()}
for mask in range(1,1<<len(all_edges)):
    bit=mask&-mask; i=bit.bit_length()-1; parent=mask^bit
    versions[mask]=ar.set_edge(versions[parent],*all_edges[i],True)
    sets[mask]=sets[parent]|{all_edges[i]}
    cycles[mask]=cycle_sets(n,sets[mask]); check(ar,versions[mask],sets[mask])
print('Exhaustive 5-vertex graph counts:',len(versions))
transitions=0
for mask,v in versions.items():
    for i,e in enumerate(all_edges):
        b=not bool(mask>>i&1); nextmask=mask^(1<<i)
        assert ar.impact(v,*e,b)==len(cycles[nextmask])-len(cycles[mask])
        w=ar.set_edge(v,*e,b)
        assert w.root==versions[nextmask].root
        assert ar.count(w)==len(cycles[nextmask])
        assert ar.set_edge(v,*e,not b) is v
        transitions+=1
print('Exhaustive toggles, root equality, impacts and no-ops:',transitions)

rng=Random(20261203); nodes=len(ar.trie.nodes)
for _ in range(2500):
    i,j=rng.randrange(1024),rng.randrange(1024); v,w=versions[i],versions[j]
    a,b=ar.diff(v,w); assert a==sets[i]-sets[j] and b==sets[j]-sets[i]
    expected=len(cycles[i]&cycles[j])
    for method in ('trial','static'):
        assert ar.common(v,w,method)==expected
        assert ar.turnover(v,w,method)==(len(cycles[i]-cycles[j]),expected,len(cycles[j]-cycles[i]))
    f=rng.sample(all_edges,rng.randrange(7))
    assert ar.part(v,f)==sum(set(f)<=c for c in cycles[i])
assert nodes==len(ar.trie.nodes)
print('Historical pairs (both common methods), diff, turnover, participation:',2500)

n=9; ar=ForkCycle(n); pool=[(ar.empty,set())]; all_edges=list(combinations(range(n),2))
for i in range(1500):
    v,es=rng.choice(pool); e=rng.choice(all_edges); b=rng.choice([True,False]);
    w=ar.set_edge(v,*e,b); es1=es|{e} if b else es-{e}; check(ar,w,es1); pool.append((w,es1))
    for x,xes in (rng.choice(pool),rng.choice(pool)):
        check(ar,x,xes)
        assert ar.common(w,x)==len(cycle_sets(n,es1)&cycle_sets(n,xes))
print('Seeded arbitrary-parent edits:',1500)

# Equal edge sets from distinct insertion orders, containment, no scratch interns.
es=list(combinations(range(5),2)); a,b=ar.empty,ar.empty
for e in es: a=ar.set_edge(a,*e,True)
for e in reversed(es): b=ar.set_edge(b,*e,True)
assert a.root==b.root and ar.count(a)==ar.count(b)==15
assert ar.common(a,ar.empty)==0
assert ar.audit(a)=={e:6 for e in es}
assert ar.part(a,[es[0],es[0]])==6
try: ar.count(ForkCycle(3).empty); raise AssertionError('foreign')
except ValueError: pass
small=ForkCycle(3,1); v=small.set_edge(small.empty,0,1,True)
try: small.set_edge(v,1,2,True); raise AssertionError('capacity')
except ValueError: pass
assert small.edges(v)=={(0,1)}
print('Independent histories, containment, duplicate edges, audit, error atomicity: PASS')

# Test all-layer inclusion-exclusion with independent tuple join enumeration.
layers=[range(2*j,2*j+2) for j in range(4)]
possible={tuple(sorted((u,v))) for j in range(4) for u in layers[j] for v in layers[(j+1)%4]}
def join(es):
    return {t for t in product(*layers) if all(tuple(sorted((t[j],t[(j+1)%4]))) in es for j in range(4))}
def layer_count(es):
    ans=0
    for mask in range(16):
        allowed={v for j in range(4) if mask>>j&1 for v in layers[j]}
        sub={e for e in es if set(e)<=allowed}
        ans+=(-1)**(4-mask.bit_count())*ForkCycle._static_count(sub)
    return ans
for _ in range(500):
    a={e for e in possible if rng.randrange(2)}; b={e for e in possible if rng.randrange(2)}
    assert layer_count(a)==len(join(a)); assert layer_count(a&b)==len(join(a)&join(b))
print('Layered cyclic-join inclusion-exclusion and intersection:',500)
print('ALL TESTS PASSED')
