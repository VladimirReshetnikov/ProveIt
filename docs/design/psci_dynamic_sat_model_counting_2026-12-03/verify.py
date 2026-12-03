"""Reproducible exact tests of the structural reductions (Python stdlib)."""
import random,math
from itertools import product
from reference import PSCI,canonical,count_cnf,states,weight_gadget,weighted_product,Shape

R=random.Random(20261203)
checks={k:0 for k in ('gadget','branched_updates','old_version_reads','path_copy_checks','layout_checks','edge_cases')}

def check_gadgets():
    for p in (2,3,4,5,7):
        ell=(p-1).bit_length()
        for a in (1,2,3):
            scope=tuple(range(1,a+1));fresh=tuple(range(a+1,a+ell+1))
            for _ in range(24):
                vals=tuple(R.randrange(p) for _ in states(scope))
                cs=weight_gadget(scope,vals,fresh)
                for assignment,w in zip(states(scope),vals):
                    assert count_cnf(scope+fresh,cs,dict(zip(scope,assignment)))==w
                    checks['gadget']+=1

def random_clause(bag):
    d=R.randrange(min(len(bag),3)+1)
    return tuple(x if R.getrandbits(1) else -x for x in R.sample(list(bag),d))

def random_instance(m,kind):
    # New variables are introduced on a tree and passed to children only.
    parents=[-1];bags=[(1,2,3)];n=3
    for v in range(1,m):
        p=0 if kind=='star' else v-1 if kind=='path' else R.randrange(v)
        parents.append(p)
        sh=R.sample(list(bags[p]),R.randrange(min(2,len(bags[p]))+1))
        new=R.randrange(2);bs=tuple(sorted(sh+list(range(n+1,n+new+1))));n+=new
        bags.append(bs)
    cls=[frozenset(canonical(random_clause(b)) for _ in range(R.randrange(3))) for b in bags]
    return bags,parents,cls

def direct(bags,cls):
    vs=sorted(set().union(*map(set,bags)));cs=set().union(*cls)
    return count_cnf(vs,cs)

def check_instance(bags,parents,cls,steps,mods=(2,3,4,5)):
    engines=[PSCI(bags,parents,cls,mode='sat'),PSCI(bags,parents,cls,mode='exact')]
    engines += [PSCI(bags,parents,cls,mode='mod',mod=p) for p in mods]
    def expected(z): return [int(z>0),z]+[z%p for p in mods]
    roots=[[e.root for e in engines]]; history=[list(cls)]; truths=[direct(bags,cls)]
    assert [e.query(r) for e,r in zip(engines,roots[0])]==expected(truths[0])
    for _ in range(steps):
        base=R.randrange(len(history));v=R.randrange(len(bags));c=canonical(random_clause(bags[v]));present=bool(R.getrandbits(1))
        cs=history[base].copy();cs[v]=cs[v]|{c} if present else cs[v]-{c}
        z=direct(bags,cs)
        new=[e.edit(r,v,c,present) for e,r in zip(engines,roots[base])]
        assert [e.query(r) for e,r in zip(engines,new)]==expected(z)
        for e,r0,r1 in zip(engines,roots[base],new):
            # Every off-path sibling is the same object, not just equal in value.
            a,b=r0,r1
            for i in e.route(v):
                for j in range(len(a.children)):
                    if j!=i: assert a.children[j] is b.children[j]
                a,b=a.children[i],b.children[i]
            assert e.last_copies<=e.depth+1
            checks['path_copy_checks']+=1
        history.append(cs);roots.append(new);truths.append(z)
        checks['branched_updates']+=1
        for j in (base,R.randrange(len(history)),0):
            assert [e.query(r) for e,r in zip(engines,roots[j])]==expected(truths[j])
            checks['old_version_reads']+=len(engines)
    for cs,rs,z in zip(history,roots,truths):
        assert [e.query(r) for e,r in zip(engines,rs)]==expected(z)
        checks['old_version_reads']+=len(engines)

def edge_cases():
    cases=[
       ([()],[-1],[frozenset()]),
       ([(1,2)],[-1],[frozenset()]),
       ([(1,),(1,),(1,),(1,)],[-1,0,0,0],[frozenset(),frozenset({(1,)}),frozenset({(1,)}),frozenset({(-1,)})]),
       ([(1,2),(1,2),(1,2),(2,3)],[-1,0,1,1],[frozenset({(1,-2)}),frozenset({(-1,2)}),frozenset(),frozenset({(3,)})]),
       ([(1,2,3,4),(1,5),(2,6),(3,7),(4,8)],[-1,0,0,0,0],[frozenset({(1,2,3)}),frozenset({(-1,5)}),frozenset({(-2,6)}),frozenset({(-3,7)}),frozenset({(-4,8)})]),
       ([(1,),(),(2,)],[-1,0,0],[frozenset(),frozenset({()}),frozenset()]),
    ]
    for b,p,c in cases:
        check_instance(b,p,c,20,mods=(2,3,4))
        checks['edge_cases']+=1
    # Explicit duplicate exclusion clauses in two light children; deleting one
    # must not remove the other's constraint. Empty and tautological clauses.
    b=[(1,),(1,),(1,),(1,)];p=[-1,0,0,0]
    c=[frozenset(),frozenset(),frozenset({(1,)}),frozenset({(1,)})]
    e=PSCI(b,p,c,mode='sat');r0=e.root
    r1=e.edit(r0,0,(-1,),True);assert e.query(r1)==0
    r2=e.edit(r1,2,(1,),False);assert e.query(r2)==0
    r3=e.edit(r2,3,(1,),False);assert e.query(r3)==1 and e.query(r1)==0
    assert e.edit(r3,0,(-1,1),True) is r3
    checks['edge_cases']+=1

def layout_checks():
    # These larger topology-only checks use empty bags so no expensive count.
    for m in (1,2,7,31,127,511,2047,8191):
        for kind in ('star','path','binary','random','comb'):
            if kind=='star': ps=[-1]+[0]*(m-1)
            elif kind=='path': ps=[-1]+list(range(m-1))
            elif kind=='binary': ps=[-1]+[(i-1)//2 for i in range(1,m)]
            elif kind=='comb': ps=[-1]+[max(0,i-2) if i%2==0 else i-1 for i in range(1,m)]
            else: ps=[-1]+[R.randrange(i) for i in range(1,m)]
            e=PSCI([()]*m,ps,[()]*m)
            assert e.shape_count<=8*m and e.depth<=10*(math.log2(m)+1)
            assert e.query()==1
            r=e.edit(e.root,m-1,(),True);assert e.query(r)==0 and e.query(e.root)==1
            checks['layout_checks']+=1
    for n in range(1,70):
        weights=[R.randrange(1,10000) for _ in range(n)];leaves=[Shape('leaf',i) for i in range(n)]
        shape=weighted_product(leaves,weights,'matmul');stack=[(shape,0)];order=[]
        while stack:
            s,d=stack.pop()
            if not s.children:
                order.append(s.info);assert d<=2*(1+math.log2(sum(weights)/weights[s.info]))+1e-9
            else: stack.extend((c,d+1) for c in reversed(s.children))
        assert order==list(range(n));checks['layout_checks']+=1

if __name__=='__main__':
    check_gadgets();edge_cases()
    for kind in ('star','path','random'):
        for _ in range(12):
            check_instance(*random_instance(R.randrange(2,8),kind),steps=12,mods=(2,3,5))
    layout_checks()
    print('PSCI deterministic verification (seed 20261203)')
    for k,v in checks.items(): print(f'{k}: {v}')
    print('Total recorded checks:',sum(checks.values()))
    print('PASS: all three modes, composite residues, gadgets, immutable branching, and weighted depth.')
    print('Exhaustive local counting and classical products are used; no asymptotic runtime or upstream theorem is tested.')
