import random
from branchorder import BranchOrder,table_rows,buckets,records

def G(a,b,I,J):return sum(w*z for x,w in a[I[0]:I[1]] for y,z in b[J[0]:J[1]] if x>y)
def E(a,b,I,J):return sum(w*z for x,w in a[I[0]:I[1]] for y,z in b[J[0]:J[1]] if x==y)
def V(a,I):
    ar=a[I[0]:I[1]];return sum(w*z for i,(x,w) in enumerate(ar) for y,z in ar[i+1:] if x>y)

def check_table(ds,v,a):
    for i,row in enumerate(table_rows(v.table)):
        I=ds.block(i)
        for j,(g,t) in enumerate(row):
            J=ds.block(j);assert g==G(a,a,I,J);assert t==(g if i<j else V(a,I) if i==j else 0)
    assert ds.a.materialize(v.pos)==a

def run():
    rng=random.Random(20261203);updates=queries=checks=0
    for n in [1,2,3,7,10,16,25,37,64]:
        for b in sorted({1,2,5,n,max(1,int(n**.5))}):
            arr=[(rng.randrange(8),rng.randrange(-4,5)) for i in range(n)]
            ds=BranchOrder(arr,8,b,3);vs=[(ds.root,arr)]
            for step in range(50):
                p,a=rng.choice(vs);k=rng.randint(1,n);idx=rng.sample(range(n),k)
                changes=[(i,(rng.randrange(8),rng.randrange(-4,5))) for i in idx]
                aa=a.copy()
                for i,r in changes:aa[i]=r
                if step%3==0:v=ds.patch(p,changes,bulk=False)
                else:v=ds.patch(p,changes,bulk=True,bucket=rng.randint(1,2*n))
                if step%5==0:
                    i=idx[0];w=ds.set(p,i,changes[0][1]);a1=a.copy();a1[i]=changes[0][1];check_table(ds,w,a1);checks+=1
                vs.append((v,aa));updates+=1;check_table(ds,v,aa);checks+=1
                back=ds.patch(v,[(i,a[i]) for i in idx],bulk=True);assert back.pos is p.pos;check_table(ds,back,a);checks+=1
                for _ in range(15):
                    u,x=rng.choice(vs);w,y=rng.choice(vs)
                    I=tuple(sorted(rng.choices(range(n+1),k=2)));J=tuple(sorted(rng.choices(range(n+1),k=2)))
                    assert ds.inv(u,I)==V(x,I)
                    assert ds.greater(u,w,I,J)==G(x,y,I,J)
                    assert ds.equal(u,w,I,J)==E(x,y,I,J)
                    assert ds.greater(u,u,I,J)==G(x,x,I,J)
                    assert list(ds.a.diff(u.pos,w.pos,I))==[(i,x[i],y[i]) for i in range(*I) if x[i]!=y[i]]
                    queries+=5
            for v,a in rng.sample(vs,10):check_table(ds,v,a);checks+=1
    # giant tied buckets, zero-sum weights, exact no-op identity, repeated replay.
    a=[(3,(-1)**i) for i in range(49)];ds=BranchOrder(a,8,7,2);v=ds.root
    assert ds.inv(v,(0,49))==0 and ds.greater(v,v,(0,49),(0,49))==0
    assert ds.patch(v,[(1,a[1])]) is v
    for _ in range(100):
        w=ds.set(v,7,(2,5));x=a.copy();x[7]=(2,5);check_table(ds,w,x);checks+=1
        assert ds.set(w,7,a[7]).pos is v.pos
    print(f'PASS: {updates} branching patches, {queries} query/difference checks, {checks} full-table checks; adversarial ties and 100 repeated forks.')
if __name__=='__main__':run()
