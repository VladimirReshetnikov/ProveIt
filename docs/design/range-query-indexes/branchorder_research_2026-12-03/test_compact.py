import random
from branchorder import CompactBranchOrder
from test_branchorder import G,E,V,check_table

def run():
    rng=random.Random(379);updates=queries=mark_checks=0
    for n in [1,2,9,31,64]:
        for h in [1,2,5,11]:
            arr=[(rng.randrange(6),rng.randrange(-3,4)) for _ in range(n)]
            ds=CompactBranchOrder(arr,6,spacing=h)
            versions=[(ds.root,arr)]
            # Long chain to reach thresholds, repeatedly fork from almost-full paths,
            # and a random branching history. Validate marks on all historical nodes.
            for step in range(160):
                if step<40:p,a=versions[-1]
                elif step<100:p,a=versions[min(2*h-1,len(versions)-1)]
                else:p,a=rng.choice(versions)
                i=rng.randrange(n);q,w=a[i];rec=((q+1)%6,rng.randrange(-3,4));aa=a.copy();aa[i]=rec
                v=ds.set(p,i,rec);versions.append((v,aa));updates+=1
                assert len(ds.marks)-1<=ds.count//h
                assert ds.nearest(v).depth>v.depth-2*h
                if step%10==0:
                    for x,ar in versions:
                        m=ds.nearest(x);assert 0<=x.depth-m.depth<2*h
                        if x.uid in ds.marks:
                            assert x.depth%h==0
                            if x.depth:assert ds.ancestor(x,x.depth-h).uid in ds.marks
                            check_table(ds,ds.marks[x.uid],ar);mark_checks+=1
                for _ in range(10):
                    u,x=rng.choice(versions);z,y=rng.choice(versions)
                    I=tuple(sorted(rng.choices(range(n+1),k=2)));J=tuple(sorted(rng.choices(range(n+1),k=2)))
                    assert ds.inv(u,I)==V(x,I)
                    assert ds.greater_same(u,I,J)==G(x,x,I,J)
                    assert ds.greater(u,z,I,J)==G(x,y,I,J)
                    assert ds.equal(u,z,I,J)==E(x,y,I,J)
                    queries+=4
            # Every historical mark and every actual stored ancestor jump is valid.
            for x,ar in versions:
                m=ds.nearest(x);assert x.depth-m.depth<2*h
                if x.uid in ds.marks:check_table(ds,ds.marks[x.uid],ar);mark_checks+=1
                for j,p in enumerate(x.jumps):assert p.depth==x.depth-2**j
    print(f'PASS: {updates} checkpoint-mode updates; {queries} query checks; {mark_checks} checkpoint-table checks; global mark charge and jump invariants.')
if __name__=='__main__':run()
